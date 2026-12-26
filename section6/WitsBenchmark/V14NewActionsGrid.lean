/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreLong

@[expose] public section

/- Same proofs and terminal closed interval as V14WindowClosedGrid, now
   in the Jumps namespace. The actual proof uses no Front or Exact data.
   Keep those independent hypotheses out of this numerical lemma. -/

/- Reuse the packet and slab calculations at the closed upper boundary.
   Source line ranges are given above each adapted section. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.ClosedGrid
open Reference Trace Parameters Reach
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000

-- V14BridgeCoreExit.lean 43-48
structure ClosedExit (T h : ℝ → ℝ) (c u r v : ℝ) : Prop where
  where_at : r ∈ Icc (48.5:ℝ) 49.4
  high : u+5.50 ≤ v
  best : Opt 0.04 (R h) r v
  before : ∀ x ∈ Ioo c r, T x ∈ Icc u (u+0.50)
  after : ∀ x, r < x → v ≤ T x

-- V14BridgeCorePosterior.lean 10-10
variable {T h : ℝ → ℝ} {c u r v z w L t : ℝ} {m : ℕ}

-- V14BridgeCorePosterior.lean 14-23
theorem packet_closed (hs : Start T c u) (hb : Best T h) (e : ClosedExit T h c u r v)
    {x : ℝ} (hx : x < r) :
    T x ≤ 45.16 ∧ (40.4 < x → 44.49 ≤ T x) := by
  have hc : c < r := by linarith only [hs.near.2,e.where_at.1]
  obtain ⟨y,hy,hyr⟩ := exists_between (max_lt hx hc)
  have hm := mono_choice (by norm_num : (0:ℝ)<0.04) hb.selected
  have hxy := hm ((le_max_left x c).trans hy.le)
  have hyt := e.before y ⟨lt_of_le_of_lt (le_max_right _ _) hy,hyr⟩
  refine ⟨by linarith only [hxy,hyt.2,hs.anchor.2],fun h' => ?_⟩
  exact hs.anchor.1.trans (e.before x ⟨by linarith only [hs.near.2,h'],hx⟩).1

-- V14BridgeCorePosterior.lean 46-88
theorem post_lower_closed (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (e : ClosedExit T (classical.fit T) c u r v)
    (hr : Ratio r m) (hz : -3.5 ≤ z) (hL : v-44.49 ≤ L)
    (hw : 0 ≤ w) (hg : 1 ≤ -z*w) (hw' : w ≤ v-45.16)
    (ho : w ≤ (v-45.16-w)*Real.exp (-L*(L/2+z))*m) :
    w ≤ v-classical.fit T (v+z) := by
  let H := (v-45.16-w)*Real.exp (-L*(L/2+z))
  have hp : 0 ≤ H := mul_nonneg (by linarith only [hw']) (Real.exp_pos _).le
  have hv : 49.99 ≤ v := by linarith only [hs.anchor.1,e.high]
  have ht := term_formula (μ:=classical.source) hm v z w
  have h₀ : ∀ᵐ x ∂classical.source, x ≠ (40.4:ℝ) := by simp [ae_iff]
  have h₁ : ∀ᵐ x ∂classical.source, x ≠ r := by simp [ae_iff]
  have h₂ : Integrable ((Ico 40.4 r).indicator (fun _ => H)) classical.source :=
    (integrable_const H).indicator measurableSet_Ico
  have h₃ : Integrable ((Ici r).indicator (fun _ => w)) classical.source :=
    (integrable_const w).indicator measurableSet_Ici
  have hi : 0 ≤ ∫ x, term v z w (T x) ∂classical.source := by
    refine le_trans ?_ (integral_mono_ae (h₂.sub h₃) ht.1 ?_)
    · rw [integral_sub' h₂ h₃,integral_indicator measurableSet_Ico,integral_indicator measurableSet_Ici,
        setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul]
      change w ≤ H*m at ho
      unfold Ratio at hr
      linarith only [mul_le_mul_of_nonneg_right ho
        (measureReal_nonneg (μ:=classical.source) (s:=Ici r)),mul_le_mul_of_nonneg_left hr hp]
    · filter_upwards [h₀,h₁] with x h₀' h₁'
      rw [Pi.sub_apply]
      rcases lt_or_gt_of_ne h₁' with hx|hx
      · rw [indicator_of_notMem (show x ∉ Ici r from not_le.mpr hx),sub_zero]
        have hh := packet_closed hs hb e hx
        by_cases ha : x ∈ Ico 40.4 r
        · rw [indicator_of_mem ha]
          exact packet_term (hh.2 (lt_of_le_of_ne ha.1 h₀'.symm)) hh.1 hv hz hL hw'
        · rw [indicator_of_notMem ha,term_exp]
          exact mul_nonneg (by linarith only [hh.1,hw']) (Real.exp_pos _).le
      · rw [indicator_of_notMem (show x ∉ Ico 40.4 r from fun hx' => not_le_of_gt hx hx'.2.le),
          indicator_of_mem (show x ∈ Ici r from hx.le),zero_sub]
        exact suffix (e.after x hx) hw hg
  rw [ht.2] at hi
  letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have ha := nonneg_of_mul_nonneg_left ((le_div_iff₀ (Wpos z 0)).mp hi |>.trans'
    (by rw [zero_mul])) (Zpos (classical.source.map T) (v+z))
  change 0 ≤ v-w-classical.fit T (v+z) at ha
  linarith only [ha]

section
open Grid Packet

-- V14BridgeCoreIntegrate.lean 9-9
variable {L U j m d : ℕ} {v z u c r : ℝ} {T h : ℝ → ℝ}

-- V14BridgeCoreIntegrate.lean 18-37
theorem slab_bound_closed (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (e : ClosedExit T (classical.fit T) c u r v)
    (hr : Ratio r m) (hl : 4516 ≤ L) (hu : 5150 ≤ U)
    (hv : (L:ℝ) ≤ 100*v) (hv' : 100*v ≤ (U:ℝ))
    (hj : j ≤ 69) (hz : z ∈ slab j) :
    20*(item L U m j:ℝ)/base ≤ Grid.loss (classical.fit T) v z := by
  have hn : (j:ℝ) ≤ 69 := by exact_mod_cast hj
  unfold item Grid.loss
  split
  next ha =>
    obtain ⟨hg,hw,ho⟩ := level_bounds hl hv hu hj hz ha
    have hw₀ : 0 ≤ level L U m j := by unfold level;positivity
    have hw' := post_lower_closed hm hs hb e hr (by linarith only [(edges hz).1,hn])
      (show v-44.49 ≤ span U by unfold span;linarith only [hv']) hw₀ hg hw ho
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ hw₀ hw' 2) (Grid.density hz)
      (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) unit_pos.le)) (sq_nonneg _))
    exact Grid.scale (amp L U m j) (down 16 (25*(j+1)^2))
  next =>
    simpa only [Nat.cast_zero,mul_zero,zero_div] using
      mul_nonneg (sq_nonneg (v-classical.fit T (v+z))) (phi_pos 0 z).le

-- V14BridgeCoreIntegrate.lean 61-86
theorem risk_bound_closed (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (e : ClosedExit T (classical.fit T) c u r v)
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
  have hloss : (fun z => (0-g z)^2 * φ 0 z) = Grid.loss h v := by
    funext z;simp [g,Grid.loss]
  have hf : Integrable (Grid.loss h v) := by rw [←hloss];exact translated_int 0 hg hi
  have he := sum_slabs (L:=L) (U:=U) (m:=m) hf
    (fun _ hj _ hz => slab_bound_closed hm hs hb e hr hl hu hv hv' hj hz) 50 (by decide)
  rw [intervalIntegral.integral_of_le (by norm_num [side])] at he
  rw [hd,translated 0 hg]
  change (d:ℝ)/1000 ≤ ∫ z, (0-g z)^2 * φ 0 z
  rw [hloss]
  refine le_trans ?_ (he.trans (setIntegral_le_integral hf
    (.of_forall fun z => mul_nonneg (sq_nonneg _) (phi_pos _ _).le)))
  rw [div_le_div_iff₀ (by norm_num) (by norm_num [base,unit])]
  unfold checked at ok
  exact_mod_cast ok

end
section
open Grid

-- V14BridgeCoreIncumbent.lean 8-8


-- V14BridgeCoreIncumbent.lean 11-33
theorem row_ceiling_closed (e : ClosedExit T h c u r v) (ht : Incumbent h) (hr : r ≤ b) :
    row 0.04 (R h) r v < 0.9408-0.04*((49.4-44.864)^2-(b-44.864)^2) := by
  have hx := e.best 44.864
  have hc : 0 ≤ r-44.864 := by linarith only [e.where_at.1]
  have hs := pow_le_pow_left₀ hc (sub_le_sub_right hr 44.864) 2
  unfold Incumbent at ht
  unfold row at ht hx ⊢
  linarith only [ht,hx,hs]

theorem impossible_closed (e : ClosedExit T h c u r v) (ht : Incumbent h) (hr : r ≤ b)
    (hy : y ≤ v) (hg : b ≤ y) (ha : a ≤ R h v)
    (hc : 0.9408-0.04*((49.4-44.864)^2-(b-44.864)^2) ≤ 0.04*(y-b)^2+a) : False := by
  have hx := row_ceiling_closed e ht hr
  unfold row at hx
  linarith only [ha,hx,hc,pow_le_pow_left₀ (sub_nonneg.mpr hg) (sub_le_sub hy hr) 2]

theorem effort_cap_closed (e : ClosedExit T h c u r v) (ht : Incumbent h) :
    v-r < 4.9 := by
  have hx := row_ceiling_closed e ht e.where_at.2
  have hr : 0 ≤ R h v := integral_nonneg fun _ => sq_nonneg _
  unfold row at hx
  by_contra! hh
  linarith only [hr,hx,pow_le_pow_left₀ (by norm_num) hh 2]

-- V14BridgeCoreShort.lean 38-62
theorem short_4940_closed (hm : Measurable T) (hs : Start T c u)
    (hb : Best T (classical.fit T)) (e : ClosedExit T (classical.fit T) c u r v)
    (ht : Incumbent (classical.fit T)) (hr : r ≤ 49.4)
    (hmass : Ratio r 5200000) : 52.63 < v := by
  have hv : 49.99 ≤ v := by linarith only [hs.anchor.1,e.high]
  by_contra! hend
  by_cases h5150 : v ≤ 51.5
  · have ha := risk_bound_closed hm hs hb e hmass grid4940_4999 (by decide) (by decide)
      (by push_cast; linarith only [hv]) (by push_cast; linarith only [h5150])
    exact impossible_closed (y:=49.99) e ht hr (by linarith only [hv]) (by norm_num) ha (by norm_num)
  by_cases h5210 : v ≤ 52.1
  · have ha := risk_bound_closed hm hs hb e hmass grid4940_5150 (by decide) (by decide)
      (by push_cast; linarith only [h5150]) (by push_cast; linarith only [h5210])
    exact impossible_closed (y:=51.5) e ht hr (by linarith only [h5150]) (by norm_num) ha (by norm_num)
  by_cases h5235 : v ≤ 52.35
  · have ha := risk_bound_closed hm hs hb e hmass grid4940_5210 (by decide) (by decide)
      (by push_cast; linarith only [h5210]) (by push_cast; linarith only [h5235])
    exact impossible_closed (y:=52.1) e ht hr (by linarith only [h5210]) (by norm_num) ha (by norm_num)
  by_cases h5255 : v ≤ 52.55
  · have ha := risk_bound_closed hm hs hb e hmass grid4940_5235 (by decide) (by decide)
      (by push_cast; linarith only [h5235]) (by push_cast; linarith only [h5255])
    exact impossible_closed (y:=52.35) e ht hr (by linarith only [h5235]) (by norm_num) ha (by norm_num)
  · have ha := risk_bound_closed hm hs hb e hmass grid4940_5255 (by decide) (by decide)
      (by push_cast; linarith only [h5255]) (by push_cast; linarith only [hend])
    exact impossible_closed (y:=52.55) e ht hr (by linarith only [h5255]) (by norm_num) ha (by norm_num)

-- V14BridgeCoreLong.lean 26-39
theorem long_exclusion_closed (hb : Best T h) (e : ClosedExit T h c u r v)
    (h0 : Incumbent h) (ha : BandBounds h r v) : False := by
  have hh : onBand h r v 0 ≤ row 0.04 (R h) r v := by
    rw [hb.band_identity e.best 0]
    exact le_add_of_nonneg_right (off_nonneg h v)
  rcases le_total r 49.25 with h₁|h₁
  · linarith only [hh,ha.first h₁,row_ceiling_closed e h0 h₁]
  rcases le_total r 49.35 with h₂|h₂
  · linarith only [hh,ha.second h₁ h₂,row_ceiling_closed e h0 h₂]
  have hu := row_ceiling_closed e h0 e.where_at.2
  rcases le_total (v-r) 4.15 with h₃|h₃
  · linarith only [hh,ha.third h₂ h₃,hu]
  rw [hb.band_identity e.best 0.125] at hu
  linarith only [ha.fourth h₂ h₃,ha.omitted h₂ h₃,hu]

end
end Wits.Gaussian.V14.Inward.Jumps.ClosedGrid
