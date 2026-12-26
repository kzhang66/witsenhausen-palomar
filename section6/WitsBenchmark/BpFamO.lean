/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpZ
public import WitsBenchmark.CP52OuterAll_T

@[expose] public section

/-! The eight outer phases of the panel. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace Bp.O
open Wits.Gaussian.V13.FixedPath (val430 force430 nodeEll cutSpeed rootW meshScale initial pinned arcSeries arcColumns phaseVar argE ruleNode truncForce)
open Wits.Gaussian.V13.FixedPath.WideSample
open Wits.Gaussian.V14.Phase (mesh_pos)
open Wits.Gaussian.V14.Inward.Reach.Joint.Wide (yW rW valuesW)
variable {n : Fin 8} {Ve Re : List ℤ} {Vc Rc : List (List ℤ)} {Cs : List (List ℕ)} {cs ks : List ℕ} {gs es : List (List ℕ)} {F : ℤ}
theorem got (vl : VL (outer_value7 n) Ve Vc) (c : CChk outer_scale7 Ve Vc Cs cs) (K : KShape ks) (S : Shape 50 gs es)
    (h : check table zs50 qs48 Cs cs ks gs es = true) : Got (observation n) qs48 zs50 cs zr gs es := got50 (outer_within7 n) outer_scale7_pos (outer_value_cast n) vl c K S h
theorem frc (G : Got (observation n) qs48 zs50 cs zr gs es) (vl : VL (outer_value7 n) Ve Vc) (rl : VL (outer_speed7 n) Re Rc) (f : FChk outer_scale7 Ve Vc Re Rc cs gs es F) :
    |val430 (force430 (observation n))-(F:ℝ)/2^100| ≤ 2.5e-23 :=
  force_of outer_scale7_pos G vl rl (fun i j => by
    change argE (observation n) i (ruleNode j) = _
    rw [ruleNode,outer_ell_cast _ _ _ _ mesh_pos]
    rfl) (fun k => outer_rate_eq n k.succ.castSucc) f
def YTest (F y : ℤ) : Prop := |F*10^36-y*2^100| * 10^15 ≤ 27*2^100*10^36
instance (F y : ℤ) : Decidable (YTest F y) := by unfold YTest;infer_instance
theorem sample_of (h : |val430 (force430 (observation n))-(F:ℝ)/2^100| ≤ 2.5e-23) (t : YTest F (valuesW (key n))) :
    |truncForce (observation n)-yW (key n)| ≤ 2.8e-14 := by
  have hs := (outer_eight_error n).le
  have q : |(F:ℝ)*10^36-valuesW (key n)*2^100| * 10^15 ≤ 27*2^100*10^36 := by exact_mod_cast t
  have q2 : |(F:ℝ)/2^100-yW (key n)| ≤ 2.7e-14 := by
    rw [yW,show (F:ℝ)/2^100-(valuesW (key n):ℝ)/10^36 = ((F:ℝ)*10^36-valuesW (key n)*2^100)/(2^100*10^36) by (field_simp;(try ring)),abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^100*10^36),div_le_iff₀ (by positivity)]
    generalize |(F:ℝ)*10^36-valuesW (key n)*2^100| = A at q ⊢
    norm_num at q ⊢
    linarith
  have a := abs_le.mp h
  have b := abs_le.mp hs
  have c := abs_le.mp q2
  rw [abs_le]
  constructor <;> norm_num at a b c ⊢ <;> linarith [a.1,a.2,b.1,b.2,c.1,c.2]
end Bp.O
