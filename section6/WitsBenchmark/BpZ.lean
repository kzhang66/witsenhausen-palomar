/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpData
public import WitsBenchmark.BpNodes

@[expose] public section

/-! Shared node tables. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace Bp
theorem z50 : ZChk zs50 qs48 zN zD := by decide +kernel
theorem z75 : ZChk zs75 qs48 zN zD := by decide +kernel
theorem tabs : TT ttL ddL rt := by decide +kernel
abbrev zr := zv zN zD
theorem len50 : zs50.length = 50 := by decide +kernel
theorem len75 : zs75.length = 75 := by decide +kernel
theorem zr48 : zr 48 = -1 := by
  have h : zN.getD 48 0 = -1 ∧ zD.getD 48 1 = 1 := by decide +kernel
  rw [zr,zv,h.1,h.2];norm_num
theorem zr49 : zr 49 = 1 := by
  have h : zN.getD 49 0 = 1 ∧ zD.getD 49 1 = 1 := by decide +kernel
  rw [zr,zv,h.1,h.2];norm_num
instance (V : Fin 157 → ℤ) (Ve : List ℤ) (Vc : List (List ℤ)) : Decidable (VL V Ve Vc) := by unfold VL;infer_instance
/-- numeric force -/
def FChk (Sc : ℤ) (Ve : List ℤ) (Vc : List (List ℤ)) (Re : List ℤ) (Rc : List (List ℤ)) (cs : List ℕ) (gs es : List (List ℕ)) (F : ℤ) : Prop :=
  (∀ i : Fin 13, (Vc.getD i []).length = 11 ∧ (Rc.getD i []).length = 11 ∧ Ve.getD i 0 < Ve.getD (i+1) 0) ∧ (∀ k : Fin 12, |rC Re Sc (k+1)| ≤ 2^102) ∧
  100*WT zs50 qs48 cs ≤ 101*2^224 ∧ |FZ zs50 qs48 cs gs es (tC Ve Vc Re Rc ttL ddL rt Sc) (rC Re Sc)-F*2^320| ≤ 2^320
instance (Sc : ℤ) (Ve : List ℤ) (Vc : List (List ℤ)) (Re : List ℤ) (Rc : List (List ℤ)) (cs : List ℕ) (gs es : List (List ℕ)) (F : ℤ) : Decidable (FChk Sc Ve Vc Re Rc cs gs es F) := by
  unfold FChk;infer_instance
open Wits.Gaussian.V13.FixedPath (val430 force430 nodeEll cutSpeed rootW meshScale initial pinned arcSeries arcColumns phaseVar)
theorem force_of {θ : ℝ} {V R : Fin 157 → ℤ} {Sc : ℤ} {Ve Re : List ℤ} {Vc Rc : List (List ℤ)} {cs : List ℕ} {gs es : List (List ℕ)} {F : ℤ} (hS : 0 < Sc)
    (G : Got θ qs48 zs50 cs zr gs es) (vl : VL V Ve Vc) (rl : VL R Re Rc)
    (hell : ∀ (i : Fin 13) (j : Fin 48), nodeEll θ i j = (EN V R i (rootW j) meshScale:ℝ)/ED Sc V i meshScale)
    (hc : ∀ k : Fin 12, cutSpeed θ k = (R (initial k.succ.castSucc):ℝ)/Sc) (f : FChk Sc Ve Vc Re Rc cs gs es F) : |val430 (force430 θ)-(F:ℝ)/2^100| ≤ 2.5e-23 := by
  obtain ⟨f1,f2,f3,f4⟩ := f
  have h := force_err G (L:=tC Ve Vc Re Rc ttL ddL rt Sc) (R:=rC Re Sc) (tC_err hS vl rl tabs f1 hell) (fun k => ⟨rC_err hS rl hc k,f2 k⟩) f3
  generalize FZ zs50 qs48 cs gs es (tC Ve Vc Re Rc ttL ddL rt Sc) (rC Re Sc) = Y at *
  have h4 : |(Y:ℝ)-F*2^320| ≤ 2^320 := by exact_mod_cast f4
  have h5 : |(Y:ℝ)/2^420-F/2^100| ≤ 1e-30 := by
    rw [show (Y:ℝ)/2^420-F/2^100 = (Y-F*2^320)/2^420 by rw [sub_div,show (2:ℝ)^420 = 2^100*2^320 by norm_num,mul_div_mul_right _ _ (by positivity)],abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^420),
      div_le_iff₀ (by positivity)]
    exact h4.trans (by norm_num)
  refine (abs_sub_le _ ((Y:ℝ)/2^420) _).trans ?_
  linarith
theorem got50 {θ : ℝ} {V : Fin 157 → ℤ} {Sc : ℤ} {Ve : List ℤ} {Vc : List (List ℤ)} {Cs : List (List ℕ)} {cs ks : List ℕ} {gs es : List (List ℕ)} (ht : |θ-pinned| ≤ 0.004) (hS : 0 < Sc)
    (hV : ∀ b, arcSeries (arcColumns b) (phaseVar θ) = (V b:ℝ)/Sc) (vl : VL V Ve Vc) (c : CChk Sc Ve Vc Cs cs) (K : KShape ks) (S : Shape 50 gs es)
    (h : check table zs50 qs48 Cs cs ks gs es = true) : Got θ qs48 zs50 cs zr gs es :=
  got_of ht (zok_of z50) zr48 zr49 (cok_of hS hV vl c) K (by rw [len50];exact S) (by rw [len50]) h
theorem got75 {θ : ℝ} {V : Fin 157 → ℤ} {Sc : ℤ} {Ve : List ℤ} {Vc : List (List ℤ)} {Cs : List (List ℕ)} {cs ks : List ℕ} {gs es : List (List ℕ)} (ht : |θ-pinned| ≤ 0.004) (hS : 0 < Sc)
    (hV : ∀ b, arcSeries (arcColumns b) (phaseVar θ) = (V b:ℝ)/Sc) (vl : VL V Ve Vc) (c : CChk Sc Ve Vc Cs cs) (K : KShape ks) (S : Shape 75 gs es)
    (h : check table zs75 qs48 Cs cs ks gs es = true) : Got θ qs48 zs75 cs zr gs es :=
  got_of ht (zok_of z75) zr48 zr49 (cok_of hS hV vl c) K (by rw [len75];exact S) (by rw [len75];norm_num) h
end Bp
