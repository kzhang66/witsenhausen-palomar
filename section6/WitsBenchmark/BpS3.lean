/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpFamS
public import WitsBenchmark.BpO5D_M

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable section
namespace Bp.S3
open Wits.Gaussian.V14.Phase
theorem v1 : VL (value7 3) Ve Vc := by decide +kernel
theorem c1 : CChk scale7 Ve Vc Cs cs := by decide +kernel
theorem k1 : KShape ks := by decide +kernel
theorem s1 : Shape 50 gs es := by decide +kernel
theorem ok : check table zs50 qs48 Cs cs ks gs es = true := by decide +kernel
theorem got : Got (τ7 3) qs48 zs50 cs zr gs es := Bp.S.got v1 c1 k1 s1 ok
theorem r1 : VL (speed7 3) Re Rc := by decide +kernel
theorem f1 : FChk scale7 Ve Vc Re Rc cs gs es F := by decide +kernel
theorem frc : |Wits.Gaussian.V13.FixedPath.val430 (Wits.Gaussian.V13.FixedPath.force430 (τ7 3))-(F:ℝ)/2^100| ≤ 2.5e-23 := Bp.S.frc got v1 r1 f1
end Bp.S3
