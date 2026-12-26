/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleConvert
public import WitsBenchmark.BWSeed00_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Raw
set_option maxRecDepth 25000
set_option maxHeartbeats 9000000
theorem original06 : decodeCell (10^80) c06 = negative pc2 := by
  norm_num [decodeCell, recover, c06, pc2, negative, flipCoeff]

theorem original07 : decodeCell (10^80) c07 = negative pc1 := by
  norm_num [decodeCell, recover, c07, pc1, negative, flipCoeff]

theorem original08 : decodeCell (10^80) c08 = negative pc0 := by
  norm_num [decodeCell, recover, c08, pc0, negative, flipCoeff]

theorem original09 : decodeCell (10^80) c09 = pc0 := by
  norm_num [decodeCell, recover, c09, pc0]

theorem original10 : decodeCell (10^80) c10 = pc1 := by
  norm_num [decodeCell, recover, c10, pc1]

theorem original11 : decodeCell (10^80) c11 = pc2 := by
  norm_num [decodeCell, recover, c11, pc2]

end Wits.Gaussian.Reference.Rule
