/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayFastAsk0602_M
public import WitsBenchmark.V14NewInnerHigh071_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeHigh07 : Span (highCheck false 7) 0 201 :=
  (join (join ask0700 ask0701) (join ask0702 (join ask0703 ask0704)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
