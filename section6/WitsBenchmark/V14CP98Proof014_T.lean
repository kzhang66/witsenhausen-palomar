/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP98Proof006_T
public import WitsBenchmark.V14CP98Proof010
public import WitsBenchmark.V14CP98Proof013_T

@[expose] public section

/- V14E5Location -/
section

/-! Final assembly of the stronger integer labels and the E.5 conclusions.
    No choice of an orientation, a tie, or a particular optimum is made. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.E5
open Parameters Local Local.Low Location Marked Chain FitPath.Affine
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option Elab.async false
variable {T : ℝ → ℝ} {p : Parameters}

theorem integer_checks : IntegerChecks potential :=
  integer_verified Ends.points Polar.matched Mix.mixed_edges

theorem integer_bound :
    costs.program.Lower potential 16579826864 ∧ Tests costs.program potential :=
  integer_tests integer_checks


theorem located (ht : T ∈ p.canonical) (hk : p.k = 0.2) (hp : p.σ = 5) :
    Located (R (p.fit T)) ∧ Geo.Count (R (p.fit T)) ∧ Geo.Locations (R (p.fit T)) :=
  Geo.located_by_integer ht hk hp integer_checks

end Wits.Gaussian.V14.E5
end
end
