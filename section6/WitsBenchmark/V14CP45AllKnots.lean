/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP45ListedRows
public import WitsBenchmark.V14RayFastBridge
public import WitsBenchmark.V14NewInnerJoint

@[expose] public section

/-!
At both posterior radii, eliminate the compact knot hypotheses using the
registered integer tests. Every bin has sufficient price for the exact
minimizing row entry. No numerical certificate remains as an input.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 28000
set_option maxHeartbeats 7800000
set_option Elab.async false

theorem compact_knots (i : Bool) : Knots i :=
  knots_of_bills (Integer.bills_of_local
    (Integer.Fast.local_of_fast Integer.Fast.integer_tests.1 Integer.Fast.integer_tests.2) i)

theorem exact_split_price (i : Bool) (j : Bin) :
    (Listed.least i:ℝ)/10^43 < area i j :=
  Listed.full_area (compact_knots i) j

theorem actual_split_price {T : ℝ → ℝ} (ht : T ∈ classical.canonical)
    {i s : Bool} (hb : bands s T i) :
    (Listed.least i:ℝ)/10^43 ≤ exactTail T s :=
  Listed.physical_side ht (compact_knots i) hb

theorem actual_first_row {T : ℝ → ℝ} (ht : T ∈ classical.canonical)
    (hb : ∀ s, bands s T false) : TwoPass.comparisons T row1 :=
  Listed.first_row ht (compact_knots false) hb

theorem actual_second_row {T : ℝ → ℝ} (ht : T ∈ classical.canonical)
    (hb : ∀ s, bands s T true) : TwoPass.comparisons T row2 :=
  Listed.second_row ht (compact_knots true) hb

end Wits.Gaussian.V14.RayProof.Midpoint.Compact
