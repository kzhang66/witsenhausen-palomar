/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowDirection
public import Wits.Moments

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

def absorb (K z : ℝ) := (2*K^2)*(1+|z|)^2*gauss z

theorem abs_int (K : ℝ) : Integrable (absorb K) := by
  have h₁ := (Transfer.normal_int 1).norm
  have h₂ := Transfer.normal_int 2
  refine (((integrable_gaussianPDFReal 0 1).add ((h₁.const_mul 2).add h₂)).const_mul
    (2*K^2)).congr (.of_forall fun z => ?_)
  have he : gauss z = gaussianPDFReal 0 1 z := by simpa using gauss_eq z 0
  simp only [Pi.add_apply,pow_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg
    (gaussianPDFReal_nonneg _ _ _),absorb,he]
  rw [add_sq,sq_abs]
  ring

theorem gaussian_bounds {K e H z : ℝ} (hk : 1 ≤ K) (he : |e| ≤ K)
    (hh : |H| ≤ K*(1+|z|)) :
    ‖e*(1+e*z/2)*gauss z‖ ≤ absorb K z ∧ ‖e^2*gauss z‖ ≤ absorb K z ∧
    ‖-((1+e*z)*gauss z*H)‖ ≤ absorb K z ∧
    ‖-2*(e*gauss z*H)‖ ≤ absorb K z := by
  have hg : 0 < gauss z := mul_pos norm_pos (Real.exp_pos _)
  have hK : 0 < K := by linarith
  have h₁ : |1+e*z| ≤ 2*K*(1+|z|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right he (abs_nonneg z),abs_nonneg z]
  have h₂ : |1+e*z/2| ≤ 2*K*(1+|z|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_le_mul_of_nonneg_right he (abs_nonneg z),abs_nonneg z]
  have h₃ : |e| ≤ K*(1+|z|) := he.trans (le_mul_of_one_le_right hK.le (by simp))
  have h₄ : |e| ≤ 2*K*(1+|z|) := h₃.trans (by nlinarith [abs_nonneg z])
  simp only [Real.norm_eq_abs,abs_neg,abs_mul,abs_pow,abs_of_pos hg,absorb]
  refine ⟨?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul h₃ h₂ (abs_nonneg _) (by positivity)) hg.le
      ).trans_eq (by ring)
  · have hs := mul_le_mul h₃ h₄ (abs_nonneg _) (by positivity)
    rw [sq]
    exact (mul_le_mul_of_nonneg_right hs hg.le).trans_eq (by ring)
  · exact (mul_le_mul (mul_le_mul_of_nonneg_right h₁ hg.le) hh (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  · rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_right h₃ hg.le) hh (abs_nonneg _) (by positivity))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Wits.Gaussian.V13.Flow
