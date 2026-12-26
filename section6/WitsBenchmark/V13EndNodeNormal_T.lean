/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndNodeRoundTerms_M
public import WitsBenchmark.V11TailFourth

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

open TableBound
def cMin : ℝ := 9782036252449034628494333247067728762765872484915947270
def cMax : ℝ := 9782036252449034628494333247067728762765872484915947271

theorem normal_units : cMin ≤ units*unitFactor ∧ units*unitFactor ≤ cMax := by
  obtain ⟨h₁,h₂⟩ := Reference.Rule.normal_226
  norm_num [Reference.Rule.S,Reference.Rule.C] at h₁ h₂
  unfold cMin cMax units
  constructor <;> linarith only [h₁,h₂]

def mixFloor (x z : ℝ) : ℝ := ⌊max 0 z*x*cMin/units⌋
def mixCeil (x z : ℝ) : ℝ := ⌈z*x*cMax/units⌉

theorem scale_interval {l r x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hl : l ≤ units*z) (hr : units*z ≤ r) :
    mixFloor x l ≤ units * (x*unitFactor*z) ∧
    units * (x*unitFactor*z) ≤ mixCeil x r := by
  have hu := units_pos
  have hn := norm_pos
  have hb : 0 ≤ cMin := by unfold cMin;positivity
  have he : units * (x*unitFactor*z) = units*z*x*(units*unitFactor)/units := by
    field_simp
  rw [he]
  constructor
  · apply (Int.floor_le _).trans
    apply div_le_div_of_nonneg_right _ hu.le
    exact mul_le_mul (mul_le_mul_of_nonneg_right (max_le (by positivity) hl) hx)
      normal_units.1 hb (by positivity)
  · refine le_trans ?_ (Int.le_ceil _)
    apply div_le_div_of_nonneg_right _ hu.le
    have hr' : 0 ≤ r := (mul_nonneg hu.le hz).trans hr
    exact mul_le_mul (mul_le_mul_of_nonneg_right hr hx) normal_units.2
      (by positivity) (by positivity)

end Wits.Gaussian.V13.Discrete

