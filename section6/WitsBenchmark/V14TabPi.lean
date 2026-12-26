/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V11RmsMirror
public import WitsBenchmark.PracRulePacked
public import WitsBenchmark.V13EndLevelMesh

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.FitRule
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Reference.Rule Central
open Real (exp arctan)
variable {x z u v w a b d : ℝ} {n i : ℕ}
theorem angle_low (hx : 0 ≤ x) : angle 48 x ≤ arctan x := by
  have he := diff_estimate (f:=fun x => arctan x-angle 48 x)
    (fun x => (Real.hasDerivAt_arctan x).sub (angle_deriv 48 x)) (by
      intro t _
      apply sub_nonneg.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      norm_num
      positivity) hx
  simpa only [Real.arctan_zero,angle_zero,sub_zero,sub_nonneg] using he

theorem angle_high (hx : 0 ≤ x) : arctan x ≤ angle 49 x := by
  have he := diff_estimate (f:=fun x => angle 49 x-arctan x)
    (fun x => (angle_deriv 49 x).sub (Real.hasDerivAt_arctan x)) (by
      intro t _
      apply sub_nonneg.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      norm_num
      positivity) hx
  simpa only [Real.arctan_zero,angle_zero,sub_zero,sub_nonneg] using he


def πlo := 16*angle 48 (1/5) - 4*angle 49 (1/239)
def πhi := 16*angle 49 (1/5) - 4*angle 48 (1/239)

theorem pi_pair : πlo ≤ Real.pi ∧ Real.pi ≤ πhi := by
  have h1 := angle_low (by norm_num : (0:ℝ) ≤ 1/5)
  have h2 := angle_low (by norm_num : (0:ℝ) ≤ 1/239)
  have h3 := angle_high (by norm_num : (0:ℝ) ≤ 1/5)
  have h4 := angle_high (by norm_num : (0:ℝ) ≤ 1/239)
  unfold πlo πhi
  rw [four_angles]
  constructor <;> linarith only [h1,h2,h3,h4]

def U : ℝ := 2^160
def C160 : ℕ := 583054796007218040734191730443699882195345907504
theorem positive_U : 0 < U := by unfold U;positivity
theorem upper_U : 10^48 < U := by norm_num [U]

end Wits.Gaussian.V14.FitRule
