/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpFamO
public import WitsBenchmark.BpN9D_M

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable section
namespace Bp.O3
open Wits.Gaussian.V13.FixedPath.WideSample
theorem v1 : VL (outer_value7 3) Ve Vc := by decide +kernel
theorem c1 : CChk outer_scale7 Ve Vc Cs cs := by decide +kernel
theorem k1 : KShape ks := by decide +kernel
theorem s1 : Shape 50 gs es := by decide +kernel
theorem ok : check table zs50 qs48 Cs cs ks gs es = true := by decide +kernel
theorem got : Got (observation 3) qs48 zs50 cs zr gs es := Bp.O.got v1 c1 k1 s1 ok
theorem r1 : VL (outer_speed7 3) Re Rc := by decide +kernel
theorem f1 : FChk outer_scale7 Ve Vc Re Rc cs gs es F := by decide +kernel
theorem frc : |Wits.Gaussian.V13.FixedPath.val430 (Wits.Gaussian.V13.FixedPath.force430 (observation 3))-(F:ℝ)/2^100| ≤ 2.5e-23 := Bp.O.frc got v1 r1 f1
theorem y1 : Bp.O.YTest F (Wits.Gaussian.V14.Inward.Reach.Joint.Wide.valuesW (key 3)) := by decide +kernel
theorem sample : |Wits.Gaussian.V13.FixedPath.truncForce (observation 3)-Wits.Gaussian.V14.Inward.Reach.Joint.Wide.yW (key 3)| ≤ 2.8e-14 := Bp.O.sample_of frc y1
end Bp.O3
