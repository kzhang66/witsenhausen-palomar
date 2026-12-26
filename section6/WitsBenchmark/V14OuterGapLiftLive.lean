/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftMajorized
public import WitsBenchmark.V14OuterGapLiftBudget
public import WitsBenchmark.V14OuterGapLiftSlope
public import WitsBenchmark.V14OuterGapLiftConvex
public import WitsBenchmark.V14OuterGapLiftSeparation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

open Local.Low
variable {p : Parameters} {T h : ℝ → ℝ} {r u d t : ℝ}

theorem Initial.continuous (h₀ : Initial p T h r u) : Continuous h := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff h₀.policy.adm.sig.aemeasurable).mpr inferInstance
  rw [h₀.policy.fit];exact post_cont _

theorem Initial.envelope (h₀ : Initial p T h r u) (d z : ℝ) :
    Envelope (d+z) (shift h u d z) := by
  rw [shift,add_assoc]
  exact Lift.envelope (h₀.majorized _)

theorem Initial.penalized (h₀ : Initial p T h r u)
    (cv : Bool) (t : ℝ) {w : ℝ}
    (he : Avg (fun z => form cv d z (shift h u d z)) w) :
    Avg (test cv t d (shift h u d)) (w-t/2*R h u) := by
  have hh := shifted_budget h₀.continuous (by linarith [p.hs] : 0 ≤ 2*p.σ) h₀.policy.recv u d
  refine (he.minus (hh.scale (t/2))).congr (fun z => ?_) rfl
  unfold form test boosted
  ring

theorem Initial.curvature (h₀ : Initial p T h r u) (hd : d ∈ Icc (0:ℝ) 0.5) :
    0.13413 < deriv (deriv (R h)) (u+d)/2 := by
  have h₁ := second_formula h₀.continuous (by linarith [p.hs] : 0 ≤ 2*p.σ) h₀.policy.recv u d
  obtain ⟨hi,he⟩ := h₀.penalized true 2.8 h₁
  have h₂ := tail_integral hi (fun z hz => curvature_tail hd hz _)
  rw [he,middle_integral] at h₂
  have hc := h₀.continuous
  have h₃ := checkConvex hd (by unfold shift;fun_prop) (h₀.envelope d)
  linarith only [h₂,h₃,h₀.trace]

theorem Initial.derivative (h₀ : Initial p T h r u) (hd : d ∈ Icc (0.5:ℝ) 1) :
    0.04*(9.65-3.25-d)+0.0504 < deriv (R h) (u+d)/2 := by
  have h₁ := first_formula h₀.continuous (by linarith [p.hs] : 0 ≤ 2*p.σ) h₀.policy.recv u d
  obtain ⟨hi,he⟩ := h₀.penalized false 0.85 h₁
  have h₂ := tail_integral hi (fun z hz => slope_tail hd hz _)
  rw [he,middle_integral] at h₂
  have hc := h₀.continuous
  have h₃ := checkSlope hd (by unfold shift;fun_prop) (h₀.envelope d)
  linarith only [h₂,h₃,h₀.trace]

theorem Initial.separated (h₀ : Initial p T h r u) (hd : d ∈ Icc (1:ℝ) 3.5) :
    0.22+0.04*d*(12.8-d)+0.0643 < R h (u+d) := by
  have hc := h₀.continuous
  have hi := R_integrable hc (by linarith [p.hs] : 0 ≤ 2*p.σ) h₀.policy.recv (u+d)
  have he := checkSeparation hd (by unfold shift;fun_prop) (h₀.envelope d)
  apply he.trans_le
  apply le_trans _ (setIntegral_le_integral hi (s:=Ioc (-5) 5) (.of_forall fun _ => sq_nonneg _))
  rw [intervalIntegral.integral_of_le (by norm_num),←integral_indicator measurableSet_Ioc,
    ←integral_indicator measurableSet_Ioc,integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with z
  simp only [weight,shift,smul_eq_mul,indicator]
  split <;> ring

end Lift
end Gap

end Wits.Gaussian.V14.Outer
