/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewInnerHigh133_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeHigh15 : Span (highCheck true 5) 0 201 :=
  (join (join ask1500 ask1501) (join ask1502 (join ask1503 ask1504)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
