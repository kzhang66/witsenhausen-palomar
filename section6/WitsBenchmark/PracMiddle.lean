/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCostPos_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

theorem expected_gap (hl : 1.1 ≤ d) (hu : d ≤ 1.6) :
    lambda d*0.16+(0.16+0.04*d*(8.4-d)) <
      d^2*(lambda d+2*0.62-expected d) := by
  have h1 := cost_positive (by linarith : 0 ≤ d-1.1) (by linarith)
  rw [← sub_pos]
  apply lt_of_lt_of_eq h1
  unfold costPoly lambda expected
  ring

theorem middle_integral (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : deriv (R h) 0=0) (d : ℝ) :
    d^2*(lambda d+2*0.62-expected d) ≤ R h d + lambda d*R h 0 := by
  obtain ⟨hi,hi'⟩ := margin_moment d
  obtain ⟨hj,hj'⟩ := tilt_risk hc hb hg d
  obtain ⟨hk,hk'⟩ := score_integral hc hb hg
  have h0 : Integrable (fun z => (h z)^2) noise ∧ (∫ z, (h z)^2 ∂noise)=R h 0 := by
    have h1 := R_integrable hc hb hg 0
    simpa only [zero_add,zero_sub,neg_sq,R,noise] using And.intro h1 (rfl : R h 0=R h 0)
  have h1 := (integrable_const (μ := noise) (lambda d+2*0.62)).sub
    (Remote.centered_noise.1.const_mul (0.62*d))
  have h2 := hj.add (h0.1.const_mul (lambda d))
  have hh : (∫ z, d^2*((lambda d+2*0.62-0.62*d*z)-margin d z) ∂noise) ≤
      ∫ z, ((d-h z)^2*likelihood d z+lambda d*(h z)^2)-0.62*d*score h z ∂noise := by
    apply integral_mono ((h1.sub hi).const_mul _) (h2.sub (hk.const_mul _))
    intro z
    simp only [Pi.sub_apply,Pi.add_apply]
    rw [show lambda d+2*0.62-0.62*d*z=trend (d*z-d^2/2)+2*0.62 by
      unfold trend lambda;ring]
    exact stationary_square d z (h z)
  erw [integral_const_mul,integral_sub h1 hi,integral_sub (integrable_const _)
    (Remote.centered_noise.1.const_mul _),integral_sub h2 (hk.const_mul _),
    integral_add hj (h0.1.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const,probReal_univ,one_smul,
    hi',hj',hk',ha,h0.2,Remote.centered_noise.2] at hh
  simpa only [mul_zero,sub_zero] using hh

theorem middle_exclusion (hc : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) 0) (ha' : R h 0 < 0.16)
    (hl : 1.1 ≤ d) (hu : d ≤ 1.6) : 0.16+0.04*d*(8.4-d) < R h d := by
  have hh : 0 ≤ lambda d := by unfold lambda;positivity
  linarith only [middle_integral hc hb hg ha.2 d,expected_gap hl hu,
    mul_le_mul_of_nonneg_left ha'.le hh]

end Wits.Gaussian.Local.Low
