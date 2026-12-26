/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayFastAsk0000_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeHigh01 : Span (highCheck false 1) 0 201 :=
  (join (join ask0100 ask0101) (join ask0102 (join ask0103 ask0104)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
