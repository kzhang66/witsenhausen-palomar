/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreSlab
public import WitsBenchmark.V14BridgeCorePosterior

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Grid
open Packet Reference
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800
variable {L U j m d : ℕ} {v z u c r : ℝ} {T h : ℝ → ℝ}

def loss (h : ℝ → ℝ) (v z : ℝ) := (v-h (v+z))^2 * φ 0 z

theorem scale (A F : ℕ) :
    20*((A^2*3989*F:ℕ):ℝ)/base ≤ ((A:ℝ)/10000)^2*(0.3989*((F:ℝ)/unit)) := by
  norm_num [base,unit]
  exact le_of_eq (by ring)

theorem slab_bound (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (e : Exit T (classical.fit T) c u r v)
    (hr : Ratio r m) (hl : 4516 ≤ L) (hu : 5150 ≤ U)
    (hv : (L:ℝ) ≤ 100*v) (hv' : 100*v ≤ (U:ℝ))
    (hj : j ≤ 69) (hz : z ∈ slab j) :
    20*(item L U m j:ℝ)/base ≤ loss (classical.fit T) v z := by
  have hn : (j:ℝ) ≤ 69 := by exact_mod_cast hj
  unfold item loss
  split
  next ha =>
    obtain ⟨hg,hw,ho⟩ := level_bounds hl hv hu hj hz ha
    have hw₀ : 0 ≤ level L U m j := by unfold level;positivity
    have hw' := post_lower hm hs hb e hr (by linarith only [(edges hz).1,hn])
      (show v-44.49 ≤ span U by unfold span;linarith only [hv']) hw₀ hg hw ho
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ hw₀ hw' 2) (density hz)
      (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) unit_pos.le)) (sq_nonneg _))
    exact scale (amp L U m j) (down 16 (25*(j+1)^2))
  next =>
    simpa only [Nat.cast_zero,mul_zero,zero_div] using
      mul_nonneg (sq_nonneg (v-classical.fit T (v+z))) (phi_pos 0 z).le

theorem sum_slabs {f : ℝ → ℝ} (hf : Integrable f)
    (he : ∀ j ≤ 69, ∀ z ∈ slab j, 20*(item L U m j:ℝ)/base ≤ f z)
    (n : ℕ) (hn : n ≤ 50) :
    (total L U m n:ℝ)/base ≤ ∫ z in side (20+n)..side 20, f z := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h₀ : side (20+n+1) ≤ side (20+n) := by unfold side;push_cast;linarith
    have h₁ : (item L U m (20+n):ℝ)/base ≤ ∫ z in side (20+n+1)..side (20+n), f z := by
      rw [intervalIntegral.integral_of_le h₀]
      have hl : IntegrableOn (fun _ => 20*(item L U m (20+n):ℝ)/base) (slab (20+n)) :=
        continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      refine le_trans ?_ (setIntegral_mono_on hl hf.integrableOn measurableSet_Ioc
        (he (20+n) (by omega)))
      rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h₀)]
      unfold side;push_cast
      exact le_of_eq (by ring)
    rw [total,Nat.cast_add,add_div,add_comm,Nat.add_succ,
      ←intervalIntegral.integral_add_adjacent_intervals
        (show IntervalIntegrable f volume (side (20+n+1)) (side (20+n)) from hf.intervalIntegrable) hf.intervalIntegrable]
    exact add_le_add h₁ (ih (by omega))

theorem risk_bound (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (e : Exit T (classical.fit T) c u r v)
    (hr : Ratio r m) (ok : checked L U m d) (hl : 4516 ≤ L) (hu : 5150 ≤ U)
    (hv : (L:ℝ) ≤ 100*v) (hv' : 100*v ≤ (U:ℝ)) :
    (d:ℝ)/1000 ≤ R (classical.fit T) v := by
  let h := classical.fit T
  let g := fun z => h (v+z)-v
  have hc : Continuous h := hb.cont
  have hg : Measurable g := by unfold g;fun_prop
  have hi : Integrable (fun z => (0-g (0+z))^2) noise := by
    simpa [g,h,noise] using R_integrable hb.cont (by norm_num : (0:ℝ) ≤ 8) hb.growth v
  have hd : R (classical.fit T) v = R g 0 := by simp [R,g,h]
  have hloss : (fun z => (0-g z)^2 * φ 0 z) = loss h v := by
    funext z;simp [g,loss]
  have hf : Integrable (loss h v) := by rw [←hloss];exact translated_int 0 hg hi
  have he := sum_slabs (L:=L) (U:=U) (m:=m) hf
    (fun _ hj _ hz => slab_bound hm hs hb e hr hl hu hv hv' hj hz) 50 (by decide)
  rw [intervalIntegral.integral_of_le (by norm_num [side])] at he
  rw [hd,translated 0 hg]
  change (d:ℝ)/1000 ≤ ∫ z, (0-g z)^2 * φ 0 z
  rw [hloss]
  refine le_trans ?_ (he.trans (setIntegral_le_integral hf
    (.of_forall fun z => mul_nonneg (sq_nonneg _) (phi_pos _ _).le)))
  rw [div_le_div_iff₀ (by norm_num) (by norm_num [base,unit])]
  unfold checked at ok
  exact_mod_cast ok

end Wits.Gaussian.V14.Inward.Reach.Grid
