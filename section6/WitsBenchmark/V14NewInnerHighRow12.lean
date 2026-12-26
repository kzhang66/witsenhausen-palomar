/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewInnerHigh102_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeHigh12 : Span (highCheck true 2) 0 201 :=
  (join (join ask1200 ask1201) (join ask1202 (join ask1203 ask1204)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
