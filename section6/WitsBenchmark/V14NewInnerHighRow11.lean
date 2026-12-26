/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewInnerHigh102_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeHigh11 : Span (highCheck true 1) 0 201 :=
  (join (join ask1100 ask1101) (join ask1102 (join ask1103 ask1104)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
