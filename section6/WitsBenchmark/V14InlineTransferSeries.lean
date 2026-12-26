/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferMills

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open TableBound
def series4 (x : ℝ) := bell x/x - bell x/x^3 + 3*(bell x/x^5) -
  15*(bell x/x^7) + 105*(bell x/x^9)
def series6 (x : ℝ) := series4 x - 945*(bell x/x^11) + 10395*(bell x/x^13)
def series7 (x : ℝ) := series6 x - 135135*(bell x/x^15)

theorem mills4 {x : ℝ} (hx : 0 < x) : TableBound.Q x ≤ series4 x := by
  have h₀ := rem_step 0 hx
  have h₂ := rem_step 2 hx
  have h₄ := rem_step 4 hx
  have h₆ := rem_step 6 hx
  have h₈ := rem_step 8 hx
  norm_num [rem₀] at h₀ h₂ h₄ h₆ h₈
  unfold series4
  linarith only [h₀,h₂,h₄,h₆,h₈,rem_nn 10 hx]

theorem mills67 {x : ℝ} (hx : 0 < x) : TableBound.Q x ∈ Icc (series7 x) (series6 x) := by
  have h₀ := rem_step 0 hx
  have h₂ := rem_step 2 hx
  have h₄ := rem_step 4 hx
  have h₆ := rem_step 6 hx
  have h₈ := rem_step 8 hx
  have h₁₀ := rem_step 10 hx
  have h₁₂ := rem_step 12 hx
  have h₁₄ := rem_step 14 hx
  norm_num [rem₀] at h₀ h₂ h₄ h₆ h₈ h₁₀ h₁₂ h₁₄
  unfold series7 series6 series4
  constructor <;> linarith only
    [h₀,h₂,h₄,h₆,h₈,h₁₀,h₁₂,h₁₄,rem_nn 14 hx,rem_nn 16 hx]

theorem ray_mills {x : ℝ} (hx : 0 < x) :
    TableBound.Q x ≤ bell x*(1-x⁻¹^2+3*x⁻¹^4-15*x⁻¹^6+105*x⁻¹^8)/x := by
  refine (mills4 hx).trans_eq ?_
  unfold series4
  field_simp [hx.ne']

end Wits.Gaussian.V14.InlineTransfer
