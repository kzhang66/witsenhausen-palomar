/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayFastAsk0301_M
public import WitsBenchmark.V14RayFastAsk0602_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeHigh06 : Span (highCheck false 6) 0 201 :=
  (join (join ask0600 ask0601) (join ask0602 (join ask0603 ask0604)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
