/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewInnerHigh133_M
public import WitsBenchmark.V14NewInnerHigh164_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeHigh16 : Span (highCheck true 6) 0 201 :=
  (join (join ask1600 ask1601) (join ask1602 (join ask1603 ask1604)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
