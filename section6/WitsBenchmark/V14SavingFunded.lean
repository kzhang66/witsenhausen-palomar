/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHSold
public import WitsBenchmark.V14SavingActualKnot
public import WitsBenchmark.V14SavingPureAllSales
public import WitsBenchmark.V14SavingPureCheckSumFinal

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

theorem knot_proven (hp : p.σ = 5) (n : ℕ) (hn : n < 11963) : KnotCap p n :=
  actual_knot hp (valid_taxes pay613 all_sales) n hn

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
