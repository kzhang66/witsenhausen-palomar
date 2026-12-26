/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpZ

@[expose] public section

/-! The seven phases at distance `3.5e-8`. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace Bp.S
open Wits.Gaussian.V13.FixedPath (val430 force430 nodeEll cutSpeed rootW meshScale initial pinned arcSeries arcColumns phaseVar argE ruleNode)
open Wits.Gaussian.V14.Phase
variable {n : Fin 7} {Ve Re : List ℤ} {Vc Rc : List (List ℤ)} {Cs : List (List ℕ)} {cs ks : List ℕ} {gs es : List (List ℕ)} {F : ℤ}
theorem got (vl : VL (value7 n) Ve Vc) (c : CChk scale7 Ve Vc Cs cs) (K : KShape ks) (S : Shape 50 gs es)
    (h : check table zs50 qs48 Cs cs ks gs es = true) : Got (τ7 n) qs48 zs50 cs zr gs es := got50 (within7 n) scale7_pos (value_cast n) vl c K S h
theorem frc (G : Got (τ7 n) qs48 zs50 cs zr gs es) (vl : VL (value7 n) Ve Vc) (rl : VL (speed7 n) Re Rc) (f : FChk scale7 Ve Vc Re Rc cs gs es F) :
    |val430 (force430 (τ7 n))-(F:ℝ)/2^100| ≤ 2.5e-23 :=
  force_of scale7_pos G vl rl (fun i j => by
    change argE (τ7 n) i (ruleNode j) = _
    rw [ruleNode,ell_cast _ _ _ _ mesh_pos]
    rfl) (fun k => rate_eq n k.succ.castSucc) f
end Bp.S
