/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.V11SwapAverage

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}

namespace Inline
theorem effort_minkowski (ha : Admissible p.source T h) :
    Real.sqrt (∫ u, u^2 ∂p.source.map T) ≤ Real.sqrt (∫ x, (T x-x)^2 ∂p.source) + p.σ := by
  obtain ⟨hi,_,_⟩ := signal_moment p.source_moment.1 ha
  rw [integral_map ha.sig.aemeasurable (by apply Measurable.aestronglyMeasurable;fun_prop)]
  let c := Real.sqrt (∫ x, (T x)^2 ∂p.source)
  let a := c-p.σ
  have h1 : c^2 = (∫ x, (T x)^2 ∂p.source) :=
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
  have hσ := p.hs
  by_contra! he
  have he' : Real.sqrt (∫ x, (T x-x)^2 ∂p.source) < a := by
    unfold a c
    linarith
  have ha' := lt_of_le_of_lt (Real.sqrt_nonneg _) he'
  have hc : a+p.σ = c := sub_add_cancel _ _
  have hc' : 0 < c := by linarith
  have hh : (∫ x, (T x-x)^2 ∂p.source) < a^2 := (Real.sqrt_lt' ha').mp he'
  let b := p.σ
  have hm : (∫ x, a*b*(T x)^2 ∂p.source) ≤
      ∫ x, b*c*(T x-x)^2 + a*c*x^2 ∂p.source := by
    apply integral_mono (hi.const_mul _) ((ha.effort.const_mul _).add (p.source_moment.1.const_mul _))
    intro x
    simp only [Pi.add_apply,a,b]
    linarith only [sq_nonneg (p.σ*T x-c*x)]
  rw [integral_const_mul,integral_add (ha.effort.const_mul _) (p.source_moment.1.const_mul _),
    integral_const_mul,integral_const_mul,p.source_moment.2,← h1] at hm
  unfold b at hm
  linarith only [hm,mul_lt_mul_of_pos_left hh (mul_pos hσ hc'),
    congrArg (fun t => a*p.σ*c*t) hc]

theorem effort_bound (ha : Admissible p.source T h) (hc : p.cost T h ≤ p.k^2*p.σ^2) :
    Real.sqrt (∫ u, u^2 ∂p.source.map T) ≤ Real.sqrt (∫ x, (T x-x)^2 ∂p.source)+p.σ ∧
    Real.sqrt (∫ x, (T x-x)^2 ∂p.source)+p.σ ≤ 2*p.σ := by
  have hb : (∫ x, (T x-x)^2 ∂p.source) ≤ p.σ^2 := by
    apply le_of_mul_le_mul_left _ p.Kpos
    exact (le_add_of_nonneg_right (integral_nonneg (μ := p.source.prod noise)
      (f := squareErr T h) fun _ => sq_nonneg _)).trans hc
  have hn := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_sq p.hs.le] at hn
  exact ⟨effort_minkowski ha,by linarith⟩
end Inline

end Wits.Gaussian.V11
