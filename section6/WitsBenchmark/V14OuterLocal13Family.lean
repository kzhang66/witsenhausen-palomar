/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterFamily13
public import WitsBenchmark.V14OuterLocal13Geometry

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Local13
open Rows.Thirteen

theorem allCuts : Checked cuts := by decide +kernel
theorem allGaps : GapCheck constant := by decide +kernel

theorem terminal_offset {t : ℝ} (h : |t| ≤ 0.75) :
    12.73 < location 2 t - value 0 t ∧ 12.73 < value 12 t - location 11 t := by
  constructor
  · refine lt_of_eq_of_lt ?_ (lower13 (C:=cuts 2) (D:=constant 0) (m:=127300) h (by decide +kernel))
    norm_num
  · refine lt_of_eq_of_lt ?_ (lower13 (C:=constant 12) (D:=cuts 11) (m:=127300) h (by decide +kernel))
    norm_num

theorem family {t : ℝ} (h : |t| ≤ 0.75) : Family cells t (fun i => location i t) := by
  refine ⟨fun _ hc => moved_bounds h hc allCuts,nominal_width h,?_,
    gaps h allGaps,outer_gaps h,terminal_offset h⟩
  intro i z hz
  apply deviation i (by linarith)
  exact hz.trans (by norm_num [cellB,Axis.value])

end Local13

end Wits.Gaussian.V14.Outer
