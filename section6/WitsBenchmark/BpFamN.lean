/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpZ
public import WitsBenchmark.CP57Board_T

@[expose] public section

/-! The eleven phases of the nominal tests. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace Bp.N
open Wits.Gaussian.V14.Outer.Debit.Common.Shell.Tight
variable {n : Fin 11} {Ve : List ℤ} {Vc : List (List ℤ)} {Cs : List (List ℕ)} {cs ks : List ℕ} {gs es : List (List ℕ)}
theorem got (vl : VL (nominal_value7 n) Ve Vc) (c : CChk nominal_scale7 Ve Vc Cs cs) (K : KShape ks) (S : Shape 75 gs es)
    (h : check table zs75 qs48 Cs cs ks gs es = true) : Got (roundedPhase n) qs48 zs75 cs zr gs es := got75 (nominal_within7 n) nominal_scale7_pos (nominal_value_cast n) vl c K S h
end Bp.N
