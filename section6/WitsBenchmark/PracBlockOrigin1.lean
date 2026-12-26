/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockSeed
public import WitsBenchmark.PracRuleRowsArc
public import WitsBenchmark.PS0_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

set_option maxRecDepth 60000
set_option maxHeartbeats 300000000
set_option Elab.async false

theorem basis_Arc : psOf cellsD = basis1 := by
  rw [from_starts,atoms_Arc,launches_Arc]
  decide +kernel

theorem length_Arc : basis1.length = 624 := by decide +kernel

end Wits.Gaussian.Reference.Rule.Block
