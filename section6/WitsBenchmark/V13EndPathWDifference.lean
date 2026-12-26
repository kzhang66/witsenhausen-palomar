/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZAmplitude
public import WitsBenchmark.V13EndPathZMassError

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}


def forceFactor (u y b : ℝ) := (u-b)*(1+(u-b)*(y-u)/2)
def lossFactor (u b : ℝ) := (u-b)^2

theorem factor_lipschitz (hu : |u| ≤ 45) (hy : |y| ≤ 60) (hb : |b| ≤ 45) (hc : |c| ≤ 45) :
    |forceFactor u y b-forceFactor u y c| ≤ 10^4*|b-c| ∧
    |lossFactor u b-lossFactor u c| ≤ 200*|b-c| := by
  have ha : |u-b+(u-c)| ≤ 180 := (abs_add_le _ _).trans
    ((add_le_add ((abs_sub _ _).trans (add_le_add hu hb))
      ((abs_sub _ _).trans (add_le_add hu hc))).trans (by norm_num))
  have hd : |y-u| ≤ 105 := (abs_sub _ _).trans ((add_le_add hy hu).trans (by norm_num))
  have hf : |1+(u-b+(u-c))*(y-u)/2| ≤ (10:ℝ)^4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul ha hd (abs_nonneg _) (by norm_num)]
  have he : forceFactor u y b-forceFactor u y c =
      (1+(u-b+(u-c))*(y-u)/2)*(c-b) := by unfold forceFactor;ring
  have hk : lossFactor u b-lossFactor u c =
      (u-b+(u-c))*(c-b) := by unfold lossFactor;ring
  rw [he,hk,abs_mul,abs_mul,abs_sub_comm c b]
  exact ⟨mul_le_mul_of_nonneg_right hf (abs_nonneg _),
    mul_le_mul_of_nonneg_right (ha.trans (by norm_num)) (abs_nonneg _)⟩

theorem refit_arithmetic :
    12*(4*(10:ℝ)^4)*2*200^2*120*(6/10^47) < 1/10^33 ∧
    2*(4:ℝ)*10^4*120*(6/10^47) < 1/10^31 := by norm_num

end Wits.Gaussian.V13.FixedPath
