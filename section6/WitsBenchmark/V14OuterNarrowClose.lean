/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterNarrowCosh
public import WitsBenchmark.V14OuterFar

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13
open V13.FixedPath V13.Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem narrow_positive {W : ℝ → ℝ} {C b d : ℝ}
    (h : LocalRatio W C b) (hp : ∀ x, 0 < W x)
    (hd : |d| ≤ 0.21) (hi : Integrable (oriented W d)) :
    0 < ∫ x, oriented W d x := by
  obtain ⟨r,_,_,hs⟩ := replace_cosh b
  let k := 2*C*Real.cosh (b*r)
  have hk : 0 < k := mul_pos (mul_pos (by norm_num) h.1) (Real.cosh_pos _)
  have hb : k*(∫ x in (0:ℝ)..2.3, sameTest x) ≤
      ∫ x in (0:ℝ)..2.3, symmetric W d x := by
    have hi' : Integrable (symmetric W d) := hi.add (hi.comp_neg)
    rw [←intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (same_integral.1.const_mul k) hi'.intervalIntegrable ?_
    intro x hx
    unfold k
    rw [mul_assoc]
    have ht := mul_le_mul_of_nonneg_left (hs x hx.1)
      (mul_pos (by norm_num : (0:ℝ)<2) h.1).le
    exact ht.trans (by rw [←mul_assoc];exact symmetric_lower h hp hd hx.1 hx.2)
  have hl : 0 < ∫ x in (0:ℝ)..2.3, symmetric W d x :=
    lt_of_lt_of_le (mul_pos hk ((by norm_num : (0:ℝ)<0.12420).trans same_integral.2)) hb
  have hT : ∀ᶠ T : ℝ in atTop, (∫ x in (0:ℝ)..2.3, symmetric W d x) ≤
      ∫ x in -T..T, oriented W d x := by
    filter_upwards [eventually_ge_atTop (2.3:ℝ)] with T hT
    have hi' : Integrable (symmetric W d) := hi.add hi.comp_neg
    have hh : (∫ x in (0:ℝ)..T, symmetric W d x) = ∫ x in -T..T, oriented W d x := by
      rw [show symmetric W d = fun x => oriented W d x+oriented W d (0-x) by
        funext x;rw [zero_sub];rfl]
      have hn : Integrable (fun x => oriented W d (0-x)) :=
        (integrable_comp_sub_left _ _).mpr hi
      rw [intervalIntegral.integral_add hi.intervalIntegrable hn.intervalIntegrable,
        intervalIntegral.integral_comp_sub_left,sub_zero,zero_sub,add_comm,
        intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable]
    rw [←hh,←intervalIntegral.integral_add_adjacent_intervals
      (show IntervalIntegrable (symmetric W d) volume 0 2.3 from hi'.intervalIntegrable)
      (show IntervalIntegrable (symmetric W d) volume 2.3 T from hi'.intervalIntegrable)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hT
      (fun x hx => outside hp hd hx.1))
  exact hl.trans_le (ge_of_tendsto (intervalIntegral_tendsto_integral hi
    tendsto_neg_atTop_atBot tendsto_id) hT)

theorem close_pair (h : Data μ U V M) (a u v c d : ℝ) (hu : u = c-d) (hv : v = c+d)
    (hd : |d| ≤ 0.21) {C b : ℝ} (he : LocalRatio (fun x => w μ U V a u v (c+x)) C b) :
    0 < ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  let W := fun x => w μ U V a u v (c+x)
  let F := fun y => w μ U V a u v y*Wits.Variation.P (y-u) (y-v)
  have hoff : (fun x => F (c+x)) = oriented W d := by
    funext x
    unfold F oriented W
    rw [show c+x-u = x+d by linarith,show c+x-v = x-d by linarith]
  have h₀ := (integrable_comp_sub_left F c).mpr (Outer.P_integrable h a u v)
  have h₁ := (integrable_comp_sub_left (fun x => F (c-x)) 0).mpr h₀
  simp only [zero_sub,sub_neg_eq_add] at h₁
  change 0 < ∫ y, F y
  rw [←integral_add_left_eq_self F c]
  have h₂ : Integrable (oriented W d) := hoff ▸ h₁
  exact (integral_congr_ae (.of_forall (congrFun hoff))).symm ▸
    narrow_positive he (fun _ => w_pos h _ _ _ _) hd h₂


end Wits.Gaussian.V14.Outer.Narrow
