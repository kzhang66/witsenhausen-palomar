/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewInnerHigh133_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeHigh14 : Span (highCheck true 4) 0 201 :=
  (join (join ask1400 ask1401) (join ask1402 (join ask1403 ask1404)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
