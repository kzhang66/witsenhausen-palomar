/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17UpKer
public import WitsBenchmark.R17Walk

@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 14: the test of one row of upper prices: constants, one pass,
four times six products, one digit a price. -/
open Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 2000

/-! ### Prices -/
/-- One price: digit against a leaf. -/
def prU (X₀ X₁ X₂ X₃ Dg C i K s m N : ℕ) : Bool := Nat.ble (Nat.mul (Nat.add (dig (px X₀ X₁ X₂ X₃ K) (Nat.add Dg (Nat.shiftRight K 2))) C) 125)
  (Nat.shiftLeft (dHi (leafHi s m N i)) 60)
/-- Six products. -/
def mix6 (L : ℕ → ℕ → ℕ) (r F₀ F₁ F₂ F₃ F₄ F₅ : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (L 0 r) F₀) (Nat.mul (L 1 r) F₁))
  (Nat.add (Nat.mul (L 2 r) F₂) (Nat.mul (L 3 r) F₃))) (Nat.add (Nat.mul (L 4 r) F₄) (Nat.mul (L 5 r) F₅))
/-- The window of columns is `lo ≤ K < hi`; the column `hi` is compared with "no value". -/
def fin4 (L : ℕ → ℕ → ℕ) (Dg C : ℕ) (t : RT) (i lo hi F₀ F₁ F₂ F₃ F₄ F₅ S : ℕ) : Bool :=
  also (Nat.ble S 281474976710656) (
    force (mix6 L 0 F₀ F₁ F₂ F₃ F₄ F₅) fun X₀ => force (mix6 L 1 F₀ F₁ F₂ F₃ F₄ F₅) fun X₁ =>
    force (mix6 L 2 F₀ F₁ F₂ F₃ F₄ F₅) fun X₂ => force (mix6 L 3 F₀ F₁ F₂ F₃ F₄ F₅) fun X₃ =>
    also (prU X₀ X₁ X₂ X₃ Dg C i hi (Nat.succ i) i 0) (tw lo hi (prU X₀ X₁ X₂ X₃ Dg C i) t 0 320))
theorem mix6_eq (L : ℕ → ℕ → ℕ) (r : ℕ) (F : ℕ → ℕ) : mix6 L r (F 0) (F 1) (F 2) (F 3) (F 4) (F 5) = ∑ q ∈ range 6, L q r*F q := by
  simp only [sum_range_succ,sum_range_zero]
  change L 0 r*F 0+L 1 r*F 1+(L 2 r*F 2+L 3 r*F 3)+(L 4 r*F 4+L 5 r*F 5) = _
  ring
theorem prU_ok {X : ℕ → ℕ} {Dg C i K s m N : ℕ} (h : prU (X 0) (X 1) (X 2) (X 3) Dg C i K s m N = true) :
    (dig (X (K%4)) (Dg+K/4)+C)*125 ≤ dHi (leafHi s m N i)*2^60 := by
  have := le_of_ble h
  rw [px_eq,shr2,show Nat.shiftLeft (dHi (leafHi s m N i)) 60 = _*2^60 from Nat.shiftLeft_eq _ _] at this
  exact this
theorem fin4_ok {L : ℕ → ℕ → ℕ} {Dg C i lo hi S : ℕ} {t : RT} {F : ℕ → ℕ} (h1 : 1 ≤ i) (hs : sgl t 0 320 = true) (hn : hi ≤ 320) (ho : t.at leafHi hi i = 0)
    (h : fin4 L Dg C t i lo hi (F 0) (F 1) (F 2) (F 3) (F 4) (F 5) S = true) :
    S ≤ 2^48 ∧ ∀ K, lo ≤ K → K ≤ hi → (dig (∑ q ∈ range 6, L q (K%4)*F q) (Dg+K/4)+C)*125 ≤ dHi (t.at leafHi K i)*2^60 := by
  unfold fin4 at h
  simp only [force_eq] at h
  obtain ⟨h₀,h⟩ := also_true h
  obtain ⟨h₁,h₂⟩ := also_true h
  refine ⟨(le_of_ble h₀).trans (by norm_num),fun K a b => ?_⟩
  rcases Nat.lt_or_eq_of_le b with b|rfl
  · refine tw_ok (P:=fun K x => (dig (∑ q ∈ range 6, L q (K%4)*F q) (Dg+K/4)+C)*125 ≤ dHi x*2^60) leafHi i (hi0 h1) ?_ hs h₂ K (Nat.zero_le K) (by omega) a b
    intro K s m N _ _ hh
    have := prU_ok (X:=fun r => mix6 L r (F 0) (F 1) (F 2) (F 3) (F 4) (F 5)) hh
    simp only [mix6_eq] at this
    exact this
  have := prU_ok (X:=fun r => mix6 L r (F 0) (F 1) (F 2) (F 3) (F 4) (F 5)) h₁
  simp only [mix6_eq] at this
  have e : leafHi (Nat.succ i) i 0 i = 0 := by
    rw [leafHi]
    rcases q : Nat.ble (Nat.succ i) i with _|_
    · rfl
    exact absurd (le_of_ble q) (Nat.not_succ_le_self i)
  rw [e] at this
  rw [ho]
  exact this

/-! ### Tables from literals -/
/-- The table behind four literals a slot. -/
def Dl (L : ℕ → ℕ → ℕ) (q i : ℕ) : ℕ := dig (L q (i%4)) (i/4)
structure Lit (L : ℕ → ℕ → ℕ) : Prop where
  size : ∀ q r, L q r < B96^426
  le : ∀ q r j, dig (L q r) j ≤ 2^45

theorem digit_row {L : ℕ → ℕ → ℕ} (hL : Lit L) {N s r : ℕ} {F : ℕ → ℕ} {w : ℕ → ℕ → ℕ} (hN : 0 < N) (hs : s+N ≤ 426)
    (hF : ∀ q, F q = ∑ i ∈ range N, w q i*B96^(N-1-i)) (hw : ∑ q ∈ range 6, ∑ i ∈ range N, w q i ≤ 2^48) :
    dig (∑ q ∈ range 6, L q r*F q) (N-1+s) = ∑ q ∈ range 6, ∑ i ∈ range N, w q i*dig (L q r) (i+s) := by
  have k := corr_all (b:=B96) (A:=2^45) 6 (fun q j => dig (L q r) j) w 426 N s hN hs (fun q j => hL.le q r j)
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hw) (by rw [B96_eq];norm_num))
  have e (q : ℕ) : L q r = ∑ j ∈ range 426, dig (L q r) j*B96^j := by
    have := digits_eq (b:=B96) (by rw [B96_eq];positivity) 426 (L q r) (hL.size q r)
    simp only [dig_eq]
    exact this
  have e₂ : ∑ q ∈ range 6, L q r*F q = ∑ q ∈ range 6, (∑ j ∈ range 426, dig (L q r) j*B96^j)*(∑ i ∈ range N, w q i*B96^(N-1-i)) :=
    sum_congr rfl fun q _ => by rw [hF q,←e q]
  rw [dig_eq,e₂]
  exact k

/-! ### Constants of a row -/
def dc (e a d : ℕ) : ℕ := Nat.succ (Nat.div (Nat.mul e a) d)
theorem dc_ok {Y V : ℝ} {e a d : ℕ} (hd : 0 < d) (h : Y*2^160 ≤ e) (hV : V*d = Y*2^160*a) : V ≤ dc e a d := by
  have h₁ := div_hi (Nat.mul e a) hd
  have d₀ : (0:ℝ) < d := Nat.cast_pos.mpr hd
  unfold dc
  rw [Nat.cast_succ]
  refine le_trans ?_ h₁
  rw [le_div_iff₀ d₀,hV,Nat.mul_eq,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
theorem dc_one {V : ℝ} {e a d : ℕ} (hd : 0 < d) (hV : V*d = e*a) : V ≤ dc e a d := by
  have h₁ := div_hi (Nat.mul e a) hd
  have d₀ : (0:ℝ) < d := Nat.cast_pos.mpr hd
  unfold dc
  rw [Nat.cast_succ]
  refine le_trans ?_ h₁
  rw [le_div_iff₀ d₀,hV,Nat.mul_eq,Nat.cast_mul]

/-- First knot apart, counted 19 times. -/
def fst (yS al b₁ b₂ b₃ E L de h₁ h₂ hL c₃ c₄ d₄ c₅ e₁ e₂ e₃ e₄ e₅ : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (n P R p r a b : ℕ) : Bool :=
  lp yS al b₁ b₂ b₃ E L de h₁ h₂ hL c₃ c₄ d₄ c₅ e₁ e₂ e₃ e₄ e₅ k n (up P R) (up R e₃) (up p e₁) (up r e₂) (up a e₄) (up b e₅)
      (kw 10001 100 (up (Nat.mul 19 P) (kA yS al p)) (kA yS al p))
      (kw 20014 100 (up (Nat.mul 19 P) (kA yS al p)) (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b))
      (kw 10012 100 (up (Nat.mul 19 P) (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b)) (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b))
      (kw c₃ 104 (up (Nat.mul 19 P) (kA yS al p)) (kH h₁ h₂ hL p r))
      (kx2 c₄ d₄ (up (Nat.mul 19 P) (kA yS al p)) (up (Nat.mul 19 P) (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b)) (kH h₁ h₂ hL p r))
      (kw c₅ 104 (up (Nat.mul 19 P) (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b)) (kH h₁ h₂ hL p r))
      (six 0 (kw 10001 100 (up (Nat.mul 19 P) (kA yS al p)) (kA yS al p))
        (kw 20014 100 (up (Nat.mul 19 P) (kA yS al p)) (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b))
        (kw 10012 100 (up (Nat.mul 19 P) (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b)) (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b))
        (kw c₃ 104 (up (Nat.mul 19 P) (kA yS al p)) (kH h₁ h₂ hL p r))
        (kx2 c₄ d₄ (up (Nat.mul 19 P) (kA yS al p)) (up (Nat.mul 19 P) (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b)) (kH h₁ h₂ hL p r))
        (kw c₅ 104 (up (Nat.mul 19 P) (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b)) (kH h₁ h₂ hL p r)))
def Co.fst (o : Co) := R17.fst o.yS o.al o.b₁ o.b₂ o.b₃ o.E o.L o.de o.h₁ o.h₂ o.hL o.c₃ o.c₄ o.d₄ o.c₅ o.e₁ o.e₂ o.e₃ o.e₄ o.e₅
theorem Co.fst_eq (o : Co) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (n P R p r a b : ℕ) :
    o.fst k n P R p r a b = o.go k n (up P R) (up R o.e₃) (up p o.e₁) (up r o.e₂) (up a o.e₄) (up b o.e₅) (o.w (n+1) (19*P) p r a b)
      (six 0 (o.w (n+1) (19*P) p r a b 0) (o.w (n+1) (19*P) p r a b 1) (o.w (n+1) (19*P) p r a b 2) (o.w (n+1) (19*P) p r a b 3) (o.w (n+1) (19*P) p r a b 4) (o.w (n+1) (19*P) p r a b 5)) := rfl

/-- How often a knot counts. -/
def mu (N i : ℕ) : ℝ := (if i = 0 then 19 else if i = N-1 then 31 else 1)
theorem mu_sum {N : ℕ} (hN : 2 ≤ N) (f : ℕ → ℝ) : ∑ i ∈ range N, mu N i*f i = ∑ i ∈ range N, f i+18*f 0+30*f (N-1) := by
  have e (i : ℕ) : mu N i*f i = f i+(if i = 0 then 18*f 0 else 0)+(if i = N-1 then 30*f (N-1) else 0) := by
    unfold mu
    split_ifs with h₁ h₂ h₂
    · omega
    · rw [h₁];ring
    · rw [h₂];ring
    ring
  simp only [e,sum_add_distrib,sum_ite_eq']
  rw [if_pos (Finset.mem_range.mpr (by omega)),if_pos (Finset.mem_range.mpr (by omega))]

theorem fst_ok {o : Co} {p : Par} {y : ℝ} {z N : ℕ} (hy : 4.2 ≤ y) (h : o.Ok p y z N) (hp : p.Ok) {k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (hN : 2 ≤ N)
    {P R e r a b : ℕ} (s : St p y (-z) P R e r a b) (H : o.fst k (N-2) P R e r a b = true) :
    ∃ w : ℕ → ℕ → ℕ, (∀ q i, i < N → mu N i*p.Om y (-z+i) q*2^40 ≤ w q i) ∧
      ∃ F : ℕ → ℕ, (∀ q, F q = ∑ i ∈ range N, w q i*B96^(N-1-i)) ∧
      k (F 0) (F 1) (F 2) (F 3) (F 4) (F 5) (∑ q ∈ range 6, ∑ i ∈ range N, w q i) = true := by
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Nat.add_sub_cancel,Co.fst_eq,six_eq,zero_add] at H
  have hj : (((-z:ℤ)):ℝ) = ((N+2:ℕ):ℝ)-1-z-((N+1:ℕ):ℝ) := by push_cast;ring
  obtain ⟨w,hw,F,hF,hk⟩ := go_ok hy h hp N _ _ (s.next hp hy h) (by push_cast;ring) H
  refine ⟨fun q i => Nat.casesOn i (o.w (N+1) (19*P) e r a b q) (fun i => w q i),fun q i hi => ?_,F,fun q => ?_,?_⟩
  · cases i with
    | zero =>
      rw [mu,if_pos rfl,Nat.cast_zero,add_zero]
      exact weights_ok hy h hp s hj (by norm_num) (by push_cast;ring) q
    | succ i =>
      have := hw q i (by omega)
      have e : (-z:ℤ)+1+(i:ℤ) = -z+((i+1:ℕ):ℤ) := by push_cast;ring
      have e' : mu (N+2) (i+1) = if i = N then 31 else 1 := by
        unfold mu
        rw [if_neg (Nat.succ_ne_zero i)]
        congr 1
        exact propext (by omega)
      rw [e] at this
      rw [e']
      exact this
  · rw [hF q,sum_range_succ' _ (N+1)]
    simp only [Nat.sub_zero]
    change _ = _+o.w (N+1) (19*P) e r a b q*B96^(N+1)
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    congr 2
    omega
  have e : ∑ q ∈ range 6, ∑ i ∈ range (N+2), (Nat.casesOn i (o.w (N+1) (19*P) e r a b q) (fun i => w q i):ℕ) =
      ∑ q ∈ range 6, o.w (N+1) (19*P) e r a b q+∑ q ∈ range 6, ∑ i ∈ range (N+1), w q i := by
    rw [←sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_range_succ' _ (N+1)]
    exact add_comm _ _
  rw [e]
  exact hk

/-- The prices of a row are at least the row sums. -/
theorem prices_ok {o : Co} {p : Par} {y : ℝ} {z N lo hi i C : ℕ} {L : ℕ → ℕ → ℕ} {t : RT} (hy : 4.2 ≤ y) (h : o.Ok p y z N) (hp : p.Ok) (hN : 2 ≤ N) (hL : Lit L)
    {P R e r a b : ℕ} (s : St p y (-z) P R e r a b) (hz : z ≤ 210) (hM : hi/4+210-z+N ≤ 426)
    (h1 : 1 ≤ i) (hs : sgl t 0 320 = true) (hn : hi ≤ 320) (ho : t.at leafHi hi i = 0)
    (hC : (p.k^2*0.98366+farB y+(4.4e-11+4.95e-8*((p.k*p.c₀)^2+(p.k*p.c₁)^2)))*2^84 ≤ C)
    (H : o.fst (fin4 L (N-1+(210-z)) C t i lo hi) (N-2) P R e r a b = true) :
    ∀ K, lo ≤ K → K ≤ hi → p.R (Dl L) z N (K+840-4*z) y ≤ (dHi (t.at leafHi K i):ℝ)/2097152000 := by
  obtain ⟨w,hw,F,hF,hk⟩ := fst_ok hy h hp hN s H
  obtain ⟨hS,hk⟩ := fin4_ok h1 hs hn ho hk
  intro K h₁ h₂
  have k := hk K h₁ h₂
  have h₂' : K/4 ≤ hi/4 := Nat.div_le_div_right h₂
  rw [Nat.add_assoc,digit_row hL (by omega) (by omega) hF hS] at k
  have k : ((_:ℕ):ℝ) ≤ _ := Nat.cast_le.mpr k
  push_cast at k
  have e : p.R (Dl L) z N (K+840-4*z) y = ∑ i ∈ range N, mu N i*p.Q (Dl L) y (-z+i) (K+840-4*z+4*i)+
      (p.k^2*0.98366+farB y+(4.4e-11+4.95e-8*((p.k*p.c₀)^2+(p.k*p.c₁)^2))) := by
    rw [mu_sum hN]
    unfold Par.R
    simp only [Nat.cast_zero,add_zero,mul_zero]
    ring
  have m : (∑ i ∈ range N, mu N i*p.Q (Dl L) y (-z+i) (K+840-4*z+4*i))*2^84 ≤ ∑ q ∈ range 6, ∑ i ∈ range N, (w q i:ℝ)*dig (L q (K%4)) (i+(210-z+K/4)) := by
    rw [sum_comm,sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [Par.Q_eq,mul_sum,sum_mul]
    refine sum_le_sum fun q _ => ?_
    have d : Dl L q (K+840-4*z+4*i) = dig (L q (K%4)) (i+(210-z+K/4)) := by
      unfold Dl
      congr 2 <;> omega
    unfold dg
    rw [d]
    have := mul_le_mul_of_nonneg_right (hw q i (Finset.mem_range.mp hi)) (Nat.cast_nonneg (α:=ℝ) (dig (L q (K%4)) (i+(210-z+K/4))))
    refine le_trans (le_of_eq ?_) this
    ring
  rw [e,le_div_iff₀ (by norm_num)]
  linarith only [m,hC,k]

end Wits.Gaussian.V14.R17
end
