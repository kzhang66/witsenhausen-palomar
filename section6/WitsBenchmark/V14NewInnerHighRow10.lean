/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewInnerHigh071_M
public import WitsBenchmark.V14NewInnerHigh102_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeHigh10 : Span (highCheck true 0) 0 201 :=
  (join (join ask1000 ask1001) (join ask1002 (join ask1003 ask1004)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
