/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewInnerLow00_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeLow1 : Span (lowCheck true) 311 480 :=
  (join (join (join due100 due101) (join due102 (join due103 due104))) (join (join due105 (join due106 due107)) (join due108 (join due109 due110))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
