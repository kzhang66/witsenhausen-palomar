/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayFastAsk0301_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeHigh04 : Span (highCheck false 4) 0 201 :=
  (join (join ask0400 ask0401) (join ask0402 (join ask0403 ask0404)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
