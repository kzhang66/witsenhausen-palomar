/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewInnerLowSide0
public import WitsBenchmark.V14NewInnerHighRow00
public import WitsBenchmark.V14NewInnerHighRow01
public import WitsBenchmark.V14NewInnerHighRow02
public import WitsBenchmark.V14NewInnerHighRow03
public import WitsBenchmark.V14NewInnerHighRow04
public import WitsBenchmark.V14NewInnerHighRow05
public import WitsBenchmark.V14NewInnerHighRow06
public import WitsBenchmark.V14NewInnerHighRow07
public import WitsBenchmark.V14NewInnerHighRow08
public import WitsBenchmark.V14NewInnerHighRow09

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem oneRay0 : Span (lowCheck false) 311 480 ∧ ∀ m ≤ 9, Span (highCheck false m) 0 201 := by
  refine ⟨wholeLow0, ?_⟩
  intro m hm
  match m with
  | 0 => exact wholeHigh00
  | 1 => exact wholeHigh01
  | 2 => exact wholeHigh02
  | 3 => exact wholeHigh03
  | 4 => exact wholeHigh04
  | 5 => exact wholeHigh05
  | 6 => exact wholeHigh06
  | 7 => exact wholeHigh07
  | 8 => exact wholeHigh08
  | 9 => exact wholeHigh09
  | _ + 10 => omega
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
