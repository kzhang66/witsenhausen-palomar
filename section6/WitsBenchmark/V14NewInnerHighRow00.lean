/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayFastAsk0000_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeHigh00 : Span (highCheck false 0) 0 201 :=
  (join (join ask0000 ask0001) (join ask0002 (join ask0003 ask0004)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
