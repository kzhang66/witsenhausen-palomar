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
theorem original00 : decodeCell (10^80) c00 = negative pc8 := by
  norm_num [decodeCell, recover, c00, pc8, negative, flipCoeff]

theorem original01 : decodeCell (10^80) c01 = negative pc7 := by
  norm_num [decodeCell, recover, c01, pc7, negative, flipCoeff]

theorem original02 : decodeCell (10^80) c02 = negative pc6 := by
  norm_num [decodeCell, recover, c02, pc6, negative, flipCoeff]

theorem original03 : decodeCell (10^80) c03 = negative pc5 := by
  norm_num [decodeCell, recover, c03, pc5, negative, flipCoeff]

theorem original04 : decodeCell (10^80) c04 = negative pc4 := by
  norm_num [decodeCell, recover, c04, pc4, negative, flipCoeff]

theorem original05 : decodeCell (10^80) c05 = negative pc3 := by
  norm_num [decodeCell, recover, c05, pc3, negative, flipCoeff]

end Wits.Gaussian.Reference.Rule
