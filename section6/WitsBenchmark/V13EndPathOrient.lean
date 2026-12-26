/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathTilt

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {W : ℝ → ℝ} {l : ℝ}

theorem integrate_half (h : LogSlopes W) (hl : 5.5 ≤ l)
    (hi : Integrable (halfCost W l)) {a : ℝ} (ha : a ≤ 0) :
    0 ≤ ∫ x in a..l/2, halfCost W l x := by
  have hf (x z : ℝ) : IntervalIntegrable (halfCost W l) volume x z := hi.intervalIntegrable
  have ht : Continuous negTail := by unfold negTail;fun_prop
  obtain ⟨h₁,h₂,h₃,h₄⟩ := neg_integrable
  have he := (h₁.trans h₂).trans h₃
  have u := intervalIntegral.integral_mono_on ha
    ((ht.intervalIntegrable (μ:=volume) a 0).mul_const (W 1.4)) (hf _ _)
    (fun x hx => half_left h hl hx.2)
  have v := intervalIntegral.integral_mono_on (by norm_num)
    (he.mul_const (W 1.4)) (hf _ _) (fun x hx => half_mid h hl hx)
  have z := intervalIntegral.integral_mono_on (by norm_num)
    (h₄.mul_const (W 1.4)) (hf _ _) (fun x hx => half_last h hl hx)
  rw [intervalIntegral.integral_mul_const] at u v z
  have hg : 0 ≤ ∫ x in (1.8:ℝ)..l/2, halfCost W l x :=
    intervalIntegral.integral_nonneg (by linarith) (fun x hx =>
      mul_nonneg (positive_after hl (by linarith [hx.1]) hx.2).le (h.positive x).le)
  have hb : (0:ℝ) < -1.02*Real.exp (-3.3*1.4)/4.6 +
      (∫ x in (0:ℝ)..1.4, negativeB x) + ∫ x in (1.4:ℝ)..1.8, testB x :=
    lt_trans (by norm_num : (0:ℝ) < 0.12) distinct_integral
  have hn := mul_pos hb (h.positive 1.4)
  have hu := mul_le_mul_of_nonneg_right (tail_integral (a:=a)) (h.positive 1.4).le
  rw [←intervalIntegral.integral_add_adjacent_intervals (hf a 1.8) (hf _ _),
    ←intervalIntegral.integral_add_adjacent_intervals (hf a 1.4) (hf _ _),
    ←intervalIntegral.integral_add_adjacent_intervals (hf a 0) (hf _ _)]
  linarith only [hu,u,v,z,hg,hn]

theorem reflection (W : ℝ → ℝ) (l x : ℝ) :
    halfCost (fun t => W (l-t)) l x = halfCost W l (l-x) := by
  unfold halfCost Wits.Variation.P
  ring

theorem both_halves (h : LogSlopes W) (h' : LogSlopes (fun x => W (l-x)))
    (hl : 5.5 ≤ l) (hi : Integrable (halfCost W l)) :
    0 ≤ ∫ x, halfCost W l x := by
  have hj : Integrable (halfCost (fun t => W (l-t)) l) := by
    rw [show halfCost (fun t => W (l-t)) l = fun x => halfCost W l (l-x)
      from funext (reflection W l)]
    exact (integrable_comp_sub_left _ _).mpr hi
  have hw (x : ℝ) (hx : 0 ≤ x) :
      0 ≤ ∫ t in -x..l+x, halfCost W l t := by
    have hv := integrate_half h' hl hj (neg_nonpos.mpr hx)
    simp_rw [reflection W l] at hv
    rw [intervalIntegral.integral_comp_sub_left,show l-l/2=l/2 by ring,sub_neg_eq_add] at hv
    rw [←intervalIntegral.integral_add_adjacent_intervals (show IntervalIntegrable (halfCost W l) volume (-x) (l/2) from hi.intervalIntegrable)
      hi.intervalIntegrable]
    exact add_nonneg (integrate_half h hl hi (neg_nonpos.mpr hx)) hv
  exact ge_of_tendsto (intervalIntegral_tendsto_integral hi
    (a:=fun x : ℝ => -x) (b:=fun x => l+x) (l:=atTop)
    tendsto_neg_atTop_atBot (tendsto_atTop_add_const_left _ _ tendsto_id))
    ((eventually_ge_atTop 0).mono hw)

end Wits.Gaussian.V13.FixedPath
