/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewInnerHigh071_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeHigh09 : Span (highCheck false 9) 0 201 :=
  (join (join ask0900 ask0901) (join ask0902 (join ask0903 ask0904)))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
