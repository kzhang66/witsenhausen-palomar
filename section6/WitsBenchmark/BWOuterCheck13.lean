/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWOutRow
public import WitsBenchmark.V14OuterInput13

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 100000
open V13

namespace Rows.Thirteen

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem common : ∀ i, (design (fun _ => false)).passed i := by row_decide []

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 1000000 in
theorem lengthy : ∀ i, (design (fun _ => true)).passed i := by row_decide []

theorem row_checked (b : Cell → Bool) (i : Cell) : (design b).passed i := by
  have h : (design (fun _ => b i)).passed i := by
    cases b i
    · exact common i
    · exact lengthy i
  simpa only [Input.passed,Input.safe,Input.test,Input.H,Input.acceptNarrow,
    Input.acceptWide,Input.O,Input.B,design] using! h

theorem table (b : Cell → Bool) {p : Cell → ℝ} (hc : ∀ i, Covers (design b) p i) (i : Cell) :
    Table p (design b).D (design b).W i :=
  to_table (hc i) (row_checked b i)

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
