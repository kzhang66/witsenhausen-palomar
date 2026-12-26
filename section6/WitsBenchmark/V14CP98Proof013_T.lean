/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP98Proof013Part04

@[expose] public section

/- V14GeoEdgeProof -/
section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.FitPath.Affine
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
open Trace Packet Location Marked Chain
variable {T : ℝ → ℝ} {p : Parameters}

theorem integer_verified (he : Single ∧ Far) (h1 : GG) (h2 : DG ∧ GD) : IntegerChecks potential :=
  complete he.1 he.2 h1 h2.2 h2.1 Duplex.coarse_pairs


theorem integer_tests (hh : IntegerChecks potential) :
    costs.program.Lower potential 16579826864 ∧ Tests costs.program potential :=
  ⟨lower_amount (checks_labels hh),tests_of_labels (checks_labels hh)⟩

end Wits.Gaussian.V14.FitPath.Affine
end
end
