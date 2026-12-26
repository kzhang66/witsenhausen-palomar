/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewInnerLowSide1
public import WitsBenchmark.V14NewInnerHighRow10
public import WitsBenchmark.V14NewInnerHighRow11
public import WitsBenchmark.V14NewInnerHighRow12
public import WitsBenchmark.V14NewInnerHighRow13
public import WitsBenchmark.V14NewInnerHighRow14
public import WitsBenchmark.V14NewInnerHighRow15
public import WitsBenchmark.V14NewInnerHighRow16
public import WitsBenchmark.V14NewInnerHighRow17
public import WitsBenchmark.V14NewInnerHighRow18
public import WitsBenchmark.V14NewInnerHighRow19

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem oneRay1 : Span (lowCheck true) 311 480 ∧ ∀ m ≤ 9, Span (highCheck true m) 0 201 := by
  refine ⟨wholeLow1, ?_⟩
  intro m hm
  match m with
  | 0 => exact wholeHigh10
  | 1 => exact wholeHigh11
  | 2 => exact wholeHigh12
  | 3 => exact wholeHigh13
  | 4 => exact wholeHigh14
  | 5 => exact wholeHigh15
  | 6 => exact wholeHigh16
  | 7 => exact wholeHigh17
  | 8 => exact wholeHigh18
  | 9 => exact wholeHigh19
  | _ + 10 => omega
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
