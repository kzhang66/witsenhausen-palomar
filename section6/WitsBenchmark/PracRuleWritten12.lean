/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleConvert
public import WitsBenchmark.BWSeed00_M
public import WitsBenchmark.BWSeed15_M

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
theorem original12 : decodeCell (10^80) c12 = pc3 := by
  norm_num [decodeCell, recover, c12, pc3]

theorem original13 : decodeCell (10^80) c13 = pc4 := by
  norm_num [decodeCell, recover, c13, pc4]

theorem original14 : decodeCell (10^80) c14 = pc5 := by
  norm_num [decodeCell, recover, c14, pc5]

theorem original15 : decodeCell (10^80) c15 = pc6 := by
  norm_num [decodeCell, recover, c15, pc6]

theorem original16 : decodeCell (10^80) c16 = pc7 := by
  norm_num [decodeCell, recover, c16, pc7]

theorem original17 : decodeCell (10^80) c17 = pc8 := by
  norm_num [decodeCell, recover, c17, pc8]

end Wits.Gaussian.Reference.Rule
