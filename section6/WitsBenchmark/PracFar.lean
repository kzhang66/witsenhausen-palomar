/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracIntervals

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

theorem end_guard_one :
    EdgeOK 1.5 2.7 0.62 (0.7+2.7*0.16) 1.4142 2.56 ∧
    EdgeOK 1.5 2.7 0.62 (0.7+2.7*0.16) 1.4142 4 := by
  constructor <;> apply edge_cert <;> norm_num [ex]

theorem end_guard_two :
    EdgeOK 2.5 4 0.58 (0.84+4*0.16) 2 4 ∧
    EdgeOK 2.5 4 0.58 (0.84+4*0.16) 2 10.24 := by
  constructor <;> apply edge_cert <;> norm_num [ex]

theorem far_exclusion (hc : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : R h 0 < 0.16) (hl : 1.6 ≤ d) (hu : d ≤ 3.2) :
    0.16+0.04*d*(8.4-d) < R h d := by
  by_cases hh : d ≤ 2
  · have h1 : 2.56 ≤ (d-0)^2 := by nlinarith
    have h2 : (d-0)^2 ≤ 4 := by nlinarith
    have he := by_edges hc hb hg (by norm_num : (0:ℝ)<2.7) (by norm_num : (0:ℝ)<2*1.5-1)
      (by norm_num : (0:ℝ)≤0.7+2.7*0.16)
      (show 1.4142 ≤ sqrt (2*1.5-1) by apply Real.le_sqrt_of_sq_le;norm_num)
      end_guard_one.1 end_guard_one.2 h1 h2
    linarith only [he,ha,mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0 ≤ 6.4-d)]
  have h1 : 4 ≤ (d-0)^2 := by nlinarith
  have h2 : (d-0)^2 ≤ 10.24 := by nlinarith
  have he := by_edges hc hb hg (by norm_num : (0:ℝ)<4) (by norm_num : (0:ℝ)<2*2.5-1)
    (by norm_num : (0:ℝ)≤0.84+4*0.16)
    (show 2 ≤ sqrt (2*2.5-1) by apply Real.le_sqrt_of_sq_le;norm_num)
    end_guard_two.1 end_guard_two.2 h1 h2
  linarith only [he,ha,mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 5.2-d)]

end Wits.Gaussian.Local.Low
