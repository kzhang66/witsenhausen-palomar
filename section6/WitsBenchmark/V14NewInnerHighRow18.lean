/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewInnerHigh164_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeHigh18 : Span (highCheck true 8) 0 201 :=
  (join (join ask1800 ask1801) (join ask1802 (join ask1803 ask1804)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
