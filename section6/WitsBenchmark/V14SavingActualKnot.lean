/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingToKnot
public import WitsBenchmark.V14SavingPurePolyNumbers
public import WitsBenchmark.V14SavingPurePolyTotal
public import WitsBenchmark.V14SavingPureCheckPaid5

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

theorem actual_charges : ValidCharges :=
  ⟨every_weight,every_cost,every_test,pos_b_11963⟩

theorem actual_knot (hp : p.σ=5) (tax : ValidTaxes)
    (n : ℕ) (hn : n < 11963) : KnotCap p n :=
  knot_test hp actual_charges tax n hn

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
