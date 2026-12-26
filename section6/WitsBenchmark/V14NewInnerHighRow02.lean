/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayFastAsk0000_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeHigh02 : Span (highCheck false 2) 0 201 :=
  (join (join ask0200 ask0201) (join ask0202 (join ask0203 ask0204)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
