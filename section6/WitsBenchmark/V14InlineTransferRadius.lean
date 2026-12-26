/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.Bootstrap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {I D V W θ J b : ℝ}

theorem pair_cauchy (x y u v : ℝ) :
    x*u+y*v ≤ sqrt (x^2+y^2) * sqrt (u^2+v^2) := by
  rw [← Real.sqrt_mul (by positivity : 0 ≤ x^2+y^2)]
  exact le_trans (le_abs_self _) (Real.abs_le_sqrt (by
    linarith only [sq_nonneg (x*v-y*u)]))

end Wits.Gaussian.V14.InlineTransfer
