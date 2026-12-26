/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayFastAsk0000_M
public import WitsBenchmark.V14RayFastAsk0301_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeHigh03 : Span (highCheck false 3) 0 201 :=
  (join (join ask0300 ask0301) (join ask0302 (join ask0303 ask0304)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
