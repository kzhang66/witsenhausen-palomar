/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewInnerHigh071_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeHigh08 : Span (highCheck false 8) 0 201 :=
  (join (join ask0800 ask0801) (join ask0802 (join ask0803 ask0804)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
