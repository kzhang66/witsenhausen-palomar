/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYReduced
public import WitsBenchmark.PracRuleConstant
public import WitsBenchmark.PracRuleBinary

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

def d430 : ℕ := 2^430
def c430 : ℕ := 1106135170572500695891942218396651242823468309379380347383926950216250597869443342636461845530322797379299938479018464551288855599
def rad430 : ℝ := 20/(257*5^257)
def pi430 : ℝ := 16*angle 128 (1/5)-4*angle 128 (1/239)

theorem angle128 (hx : 0 ≤ x) :
    angle 128 x ≤ Real.arctan x ∧ Real.arctan x ≤ angle 128 x + x^257/257 := by
  constructor
  · have he := diff_estimate (f:=fun x => Real.arctan x-angle 128 x)
      (fun x => (Real.hasDerivAt_arctan x).sub (angle_deriv 128 x)) (by
        intro t _
        apply sub_nonneg.mpr
        apply div_le_div_of_nonneg_right _ (by positivity)
        norm_num
        positivity) hx
    simpa only [Real.arctan_zero,angle_zero,sub_zero,sub_nonneg] using he
  have he := diff_estimate (f:=fun x => angle 129 x-Real.arctan x)
    (fun x => (angle_deriv 129 x).sub (Real.hasDerivAt_arctan x)) (by
      intro t _
      apply sub_nonneg.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      norm_num
      positivity) hx
  have h : Real.arctan x ≤ angle 129 x := by
    simpa only [Real.arctan_zero,angle_zero,sub_zero,sub_nonneg] using he
  rw [show 129=128+1 by rfl,angle] at h
  norm_num at h
  exact h

set_option exponentiation.threshold 1000 in
theorem pi430_bounds : pi430-rad430 ≤ Real.pi ∧ Real.pi ≤ pi430+rad430 := by
  obtain ⟨hl,hu⟩ := angle128 (by norm_num : (0:ℝ) ≤ 1/5)
  obtain ⟨ll,lu⟩ := angle128 (by norm_num : (0:ℝ) ≤ 1/239)
  rw [four_angles,pi430,rad430]
  constructor <;> linarith only [hl,hu,ll,lu]

end Wits.Gaussian.V13.FixedPath
