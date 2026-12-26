/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewInnerLow00_M
public import WitsBenchmark.V14RayFastDue003_M
public import WitsBenchmark.V14RayFastAsk0602_M

@[expose] public section

set_option maxHeartbeats 70000000
set_option maxRecDepth 120000
set_option Elab.async false
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
theorem wholeLow0 : Span (lowCheck false) 311 480 :=
  (join (join (join due000 due001) (join due002 (join due003 due004))) (join (join due005 (join due006 due007)) (join due008 (join due009 due010))))
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer.Fast
