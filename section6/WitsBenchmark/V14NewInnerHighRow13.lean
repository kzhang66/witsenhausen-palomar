/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewInnerHigh102_M
public import WitsBenchmark.V14NewInnerHigh133_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeHigh13 : Span (highCheck true 3) 0 201 :=
  (join (join ask1300 ask1301) (join ask1302 (join ask1303 ask1304)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
