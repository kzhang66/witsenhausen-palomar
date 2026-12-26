/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpVal
public import WitsBenchmark.BpN9D_M

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable section
namespace Bp.N10
open Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
theorem a1 : nominal_ax7 10 = -130000000000000000000000000000000000000000000000000000000 := by decide +kernel
theorem a2 : nominal_den7 = 2000000000000000000000000000000000000000000000000000000000 := by decide +kernel
theorem v0 : VL (Bp.N.vl (-130000000000000000000000000000000000000000000000000000000) 2000000000000000000000000000000000000000000000000000000000) Ve Vc := by decide +kernel
theorem v1 : VL (nominal_value7 10) Ve Vc := by
  rw [←Bp.N.vl_eq a1 a2]
  exact v0
theorem c1 : CChk nominal_scale7 Ve Vc Cs cs := by decide +kernel
theorem k1 : KShape ks := by decide +kernel
theorem s1 : Shape 75 gs es := by decide +kernel
theorem ok : check table zs75 qs48 Cs cs ks gs es = true := by decide +kernel
theorem got : Got (roundedPhase 10) qs48 zs75 cs zr gs es := Bp.N.got (n:=10) v1 c1 k1 s1 ok
theorem p1 : Bp.N.PTest cs gs es := by decide +kernel
theorem verified : NominalCase 10 := Bp.N.case_of (n:=10) got p1
end Bp.N10
