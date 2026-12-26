/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpForce
public import WitsBenchmark.V14PhaseNodes

@[expose] public section

/-! Data lists against the rational definitions of a phase. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
set_option Elab.async false
noncomputable section
namespace Bp
open Finset
open Wits.Gaussian.V13.FixedPath (phaseCut phaseLength cellSeries nodeSignal nodePoint nodeWeight ruleNode ruleCoeff cheb arcSeries coeffRow phaseVar pinned nodes_checked arcColumns atIndex initial modeIndex nodeEll cutSpeed seam meshScale rootW weightW)
open Wits.Gaussian.V14.Phase (ct cd sum11 ct_eq mesh_pos)
/-- `C` is the floor of `(v/D+a) 2^224` -/
def Near (C : ℕ) (v D a : ℤ) : Prop := (C:ℤ)*D ≤ (v+a*D)*26959946667150639794667015087019630673637144422540572481103610249216 ∧ (v+a*D)*26959946667150639794667015087019630673637144422540572481103610249216 ≤ ((C:ℤ)+1)*D ∧ |v| ≤ a*D
instance (C : ℕ) (v D a : ℤ) : Decidable (Near C v D a) := by unfold Near;infer_instance
theorem Near.real {C : ℕ} {v D a : ℤ} (h : Near C v D a) (hD : 0 < D) : |(C:ℝ)-((v:ℝ)/D+a)*2^224| ≤ 1 ∧ |(v:ℝ)/D| ≤ a := by
  obtain ⟨h1,h2,h3⟩ := h
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have e : (26959946667150639794667015087019630673637144422540572481103610249216:ℝ) = 2^224 := by norm_num
  have g1 : (C:ℝ)*D ≤ (v+a*D)*2^224 := by rw [←e];exact_mod_cast h1
  have g2 : ((v:ℝ)+a*D)*2^224 ≤ (C+1)*D := by rw [←e];exact_mod_cast h2
  have g3 : |(v:ℝ)| ≤ a*D := by exact_mod_cast h3
  have k : ((v:ℝ)/D+a)*2^224 = (v+a*D)*2^224/D := by field_simp
  refine ⟨?_,by rw [abs_div,abs_of_pos hd];exact (div_le_iff₀ hd).mpr g3⟩
  rw [k,abs_le]
  have q1 := (le_div_iff₀ hd).mpr g1
  have q2 := (div_le_iff₀ hd).mpr g2
  constructor <;> linarith
/-! ### Nodes -/
section nodes
variable (Zs : List (List ℕ)) (qs : List ℕ) (N D : List ℤ)
def zv (N D : List ℤ) (r : ℕ) : ℝ := (N.getD r 0:ℝ)/(D.getD r 1:ℤ)
def ZChk : Prop := 48 ≤ Zs.length ∧ qs.length = 48 ∧ (∀ r < Zs.length, 0 < D.getD r 1 ∧ 20*|N.getD r 0| ≤ 23*D.getD r 1 ∧ (Zs.getD r []).length = 11 ∧
    ∀ k < 11, Near ((Zs.getD r []).getD k 0) (ct (N.getD r 0) (D.getD r 1) k) (D.getD r 1^k) 128) ∧
  (∀ j : Fin 48, N.getD j 0 = rootW j ∧ D.getD j 1 = meshScale) ∧
  ∀ j : Fin 48, (qs.getD j 0:ℤ)*(2*meshScale) ≤ weightW j*2^224 ∧ weightW j*2^224 ≤ ((qs.getD j 0:ℤ)+1)*(2*meshScale)
instance : Decidable (ZChk Zs qs N D) := by unfold ZChk;infer_instance
variable {Zs qs N D}
theorem zok_of (h : ZChk Zs qs N D) : ZOk Zs qs (zv N D) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  refine ⟨h1,h2,fun r hr => ?_,fun j => ?_,fun r hr => (h3 r hr).2.2.1,fun r hr k hk => ?_,fun j => ?_⟩
  · obtain ⟨a,b,-⟩ := h3 r hr
    have hd : (0:ℝ) < (D.getD r 1:ℤ) := by exact_mod_cast a
    rw [zv,abs_div,abs_of_pos hd,div_le_iff₀ hd]
    have : (20:ℝ)*|(N.getD r 0:ℝ)| ≤ 23*(D.getD r 1:ℤ) := by exact_mod_cast b
    linarith
  · rw [zv,(h4 j).1,(h4 j).2,ruleNode]
  · obtain ⟨a,-,-,b⟩ := h3 r hr
    have hd : (0:ℝ) < (D.getD r 1:ℤ) := by exact_mod_cast a
    have h := (b k hk).real (pow_pos a k)
    rw [ct_eq _ _ a,Int.cast_pow,mul_div_cancel_right₀ _ (by positivity)] at h
    rw [zv]
    simpa only [Int.cast_ofNat] using h
  · obtain ⟨a,b⟩ := h5 j
    have hm : (0:ℝ) < meshScale := by exact_mod_cast mesh_pos
    have a' : (qs.getD j 0:ℝ)*(2*meshScale) ≤ weightW j*2^224 := by exact_mod_cast a
    have b' : (weightW j:ℝ)*2^224 ≤ ((qs.getD j 0:ℝ)+1)*(2*meshScale) := by exact_mod_cast b
    have e : ruleCoeff j/2*2^224 = weightW j*2^224/(2*meshScale) := by rw [ruleCoeff];ring
    have q1 := (le_div_iff₀ (by positivity)).mpr a'
    have q2 := (div_le_iff₀ (by positivity)).mpr b'
    rw [qF,e,abs_le]
    constructor <;> linarith
end nodes
/-! ### Coefficients -/
section coef
variable {θ : ℝ} (Sc : ℤ) (Ve : List ℤ) (Vc : List (List ℤ)) (Cs : List (List ℕ)) (cs : List ℕ)
def CChk : Prop := Cs.length = 13 ∧ (∀ i : Fin 14, Near (cs.getD i 0) (Ve.getD i 0) Sc 64) ∧
  ∀ i : Fin 13, (Cs.getD i []).length = 11 ∧ ∀ k : Fin 11, Near ((Cs.getD i []).getD k 0) ((Vc.getD i []).getD k 0) Sc 64
instance : Decidable (CChk Sc Ve Vc Cs cs) := by unfold CChk;infer_instance
/-- values of the 157 arc polynomials -/
def VL (V : Fin 157 → ℤ) (Ve : List ℤ) (Vc : List (List ℤ)) : Prop := (∀ i : Fin 14, V (initial i) = Ve.getD i 0) ∧ ∀ (i : Fin 13) (k : Fin 11), V (modeIndex i k) = (Vc.getD i []).getD k 0
variable {Sc Ve Vc Cs cs}
theorem cok_of {V : Fin 157 → ℤ} (hS : 0 < Sc) (hV : ∀ b, arcSeries (arcColumns b) (phaseVar θ) = (V b:ℝ)/Sc) (hl : VL V Ve Vc) (h : CChk Sc Ve Vc Cs cs) : COk θ Cs cs := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨h1,fun i => ?_,fun i => (h3 i).1,fun i k => ?_⟩
  · have := ((h2 i).real hS).1
    rw [←hl.1,←hV] at this
    exact_mod_cast this
  · have := ((h3 i).2 k).real hS
    rw [←hl.2,←hV] at this
    exact_mod_cast this
end coef
/-! ### Speeds of the nodes -/
section ell
variable {θ : ℝ}
def EN (V R : Fin 157 → ℤ) (i : Fin 13) (x d : ℤ) : ℤ := sum11 i R (ct x d) d*d*(V (initial i.succ)-V (initial i.castSucc))-
  ((R (initial i.succ)-R (initial i.castSucc))*x+(R (initial i.succ)+R (initial i.castSucc))*d)*sum11 i V (cd x d) d
def ED (Sc : ℤ) (V : Fin 157 → ℤ) (i : Fin 13) (d : ℤ) : ℤ := d^10*Sc*d*(V (initial i.succ)-V (initial i.castSucc))
def dotZ (a : List ℤ) : List ℤ → ℤ := List.rec (motive := fun _ => List ℤ → ℤ) (fun _ => 0) (fun x _ ih b => List.rec (motive := fun _ => ℤ) 0 (fun y t _ => x*y+ih t) b) a
def tC (Ve : List ℤ) (Vc : List (List ℤ)) (Re : List ℤ) (Rc : List (List ℤ)) (tt dd : List (List ℤ)) (rt : List ℤ) (Sc : ℤ) (i j : ℕ) : ℤ :=
  ((dotZ (Rc.getD i []) (tt.getD j [])*meshScale*(Ve.getD (i+1) 0-Ve.getD i 0)-
    ((Re.getD (i+1) 0-Re.getD i 0)*rt.getD j 0+(Re.getD (i+1) 0+Re.getD i 0)*meshScale)*dotZ (Vc.getD i []) (dd.getD j []))*2^100)/
    (meshScale^10*Sc*meshScale*(Ve.getD (i+1) 0-Ve.getD i 0))
def TT (tt dd : List (List ℤ)) (rt : List ℤ) : Prop := ∀ j : Fin 48, rt.getD j 0 = rootW j ∧ (tt.getD j []).length = 11 ∧ (dd.getD j []).length = 11 ∧
  ∀ k : Fin 11, (tt.getD j []).getD k 0 = ct (rootW j) meshScale k*meshScale^(10-k.val) ∧ (dd.getD j []).getD k 0 = cd (rootW j) meshScale k*meshScale^(10-k.val)
instance (tt dd : List (List ℤ)) (rt : List ℤ) : Decidable (TT tt dd rt) := by unfold TT;infer_instance
theorem dotZ_sum (a b : List ℤ) (h : b.length = a.length) : dotZ a b = ∑ k ∈ range a.length, a.getD k 0*b.getD k 0 := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      rw [List.length_cons,sum_range_succ',show dotZ (x::a) (y::b) = x*y+dotZ a b from rfl,ih b (by simpa using h),add_comm]
      rfl
theorem dot_sum11 {V : Fin 157 → ℤ} {v : List ℤ} {t : List ℤ} {i : Fin 13} {f : ℕ → ℤ} {d : ℤ} (hv : v.length = 11) (ht : t.length = 11) (h1 : ∀ k : Fin 11, V (modeIndex i k) = v.getD k 0)
    (h2 : ∀ k : Fin 11, t.getD k 0 = f k*d^(10-k.val)) : dotZ v t = sum11 i V f d := by
  rw [dotZ_sum _ _ (by rw [hv,ht]),hv,sum11,List.sum_ofFn,←Fin.sum_univ_eq_sum_range (fun k => v.getD k 0*t.getD k 0) 11]
  exact sum_congr rfl fun k _ => by rw [h1,h2,mul_assoc]
theorem tC_err {V R : Fin 157 → ℤ} {Ve Re rt : List ℤ} {Vc Rc tt dd : List (List ℤ)} {Sc : ℤ} (hS : 0 < Sc) (hV : VL V Ve Vc) (hR : VL R Re Rc) (hT : TT tt dd rt)
    (hv : ∀ i : Fin 13, (Vc.getD i []).length = 11 ∧ (Rc.getD i []).length = 11 ∧ Ve.getD i 0 < Ve.getD (i+1) 0)
    (hell : ∀ (i : Fin 13) (j : Fin 48), nodeEll θ i j = (EN V R i (rootW j) meshScale:ℝ)/ED Sc V i meshScale) (i : Fin 13) (j : Fin 48) :
    |(tC Ve Vc Re Rc tt dd rt Sc i j:ℝ)/2^100-nodeEll θ i j| ≤ 1/2^100 := by
  obtain ⟨t1,t2,t3,t4⟩ := hT j
  obtain ⟨v1,v2,v3⟩ := hv i
  have e1 := dot_sum11 (d:=meshScale) (f:=ct (rootW j) meshScale) v2 t2 (hR.2 i) fun k => (t4 k).1
  have e2 := dot_sum11 (d:=meshScale) (f:=cd (rootW j) meshScale) v1 t3 (hV.2 i) fun k => (t4 k).2
  have a1 := hV.1 i.succ
  have a2 := hV.1 i.castSucc
  have a3 := hR.1 i.succ
  have a4 := hR.1 i.castSucc
  rw [Fin.val_succ] at a1 a3
  rw [Fin.coe_castSucc] at a2 a4
  have e : tC Ve Vc Re Rc tt dd rt Sc i j = EN V R i (rootW j) meshScale*2^100/ED Sc V i meshScale := by
    rw [tC,EN,ED,e1,e2,t1,a1,a2,a3,a4]
  have hD : 0 < ED Sc V i meshScale := by
    rw [ED,a1,a2]
    exact mul_pos (mul_pos (mul_pos (pow_pos mesh_pos _) hS) mesh_pos) (sub_pos.mpr v3)
  have hd : (0:ℝ) < ED Sc V i meshScale := by exact_mod_cast hD
  rw [e,hell]
  generalize EN V R i (rootW j) meshScale = n at *
  generalize ED Sc V i meshScale = D at *
  have h1 := Int.ediv_mul_le (n*2^100) hD.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (n*2^100) hD
  generalize n*2^100/D = q at *
  have g1 : (q:ℝ)*D ≤ n*2^100 := by exact_mod_cast h1
  have g2 : (n:ℝ)*2^100 < (q+1)*D := by exact_mod_cast h2
  have hp : (0:ℝ) < 2^100 := by positivity
  rw [div_sub_div _ _ hp.ne' hd.ne',abs_div,abs_of_pos (mul_pos hp hd),div_le_div_iff₀ (mul_pos hp hd) hp]
  have : |(q:ℝ)*(D:ℝ)-2^100*(n:ℝ)| ≤ (D:ℝ) := by rw [abs_le];constructor <;> linarith
  nlinarith
def rC (Re : List ℤ) (Sc : ℤ) (k : ℕ) : ℤ := Re.getD k 0*2^100/Sc
theorem rC_err {R : Fin 157 → ℤ} {Re : List ℤ} {Rc : List (List ℤ)} {Sc : ℤ} (hS : 0 < Sc) (hR : VL R Re Rc)
    (hc : ∀ k : Fin 12, cutSpeed θ k = (R (initial k.succ.castSucc):ℝ)/Sc) (k : Fin 12) : |(rC Re Sc (k+1):ℝ)/2^100-cutSpeed θ k| ≤ 1/2^100 := by
  have a := hR.1 k.succ.castSucc
  rw [Fin.coe_castSucc,Fin.val_succ] at a
  rw [hc,a,rC]
  generalize Re.getD (k+1) 0 = n
  have hd : (0:ℝ) < Sc := by exact_mod_cast hS
  have h1 := Int.ediv_mul_le (n*2^100) hS.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (n*2^100) hS
  generalize n*2^100/Sc = q at *
  have g1 : (q:ℝ)*Sc ≤ n*2^100 := by exact_mod_cast h1
  have g2 : (n:ℝ)*2^100 < (q+1)*Sc := by exact_mod_cast h2
  have hp : (0:ℝ) < 2^100 := by positivity
  rw [div_sub_div _ _ hp.ne' hd.ne',abs_div,abs_of_pos (mul_pos hp hd),div_le_div_iff₀ (mul_pos hp hd) hp]
  have : |(q:ℝ)*(Sc:ℝ)-2^100*(n:ℝ)| ≤ (Sc:ℝ) := by rw [abs_le];constructor <;> linarith
  nlinarith
end ell
end Bp
