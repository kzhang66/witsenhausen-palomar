/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14TabPi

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

set_option maxRecDepth 24000
set_option maxHeartbeats 48000000

theorem pi_numeric : 25/8 < πlo ∧ (C160:ℝ)^2*(2*πhi) ≤ U^2 ∧
    U^2 < ((C160:ℝ)+1)^2*(2*πhi) := by
  norm_num [πlo,πhi,angle,U,C160]

end Wits.Gaussian.V14.FitRule
