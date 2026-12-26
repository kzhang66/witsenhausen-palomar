/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayFastAsk0301_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeHigh05 : Span (highCheck false 5) 0 201 :=
  (join (join ask0500 ask0501) (join ask0502 (join ask0503 ask0504)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
