/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17LoCell
public import WitsBenchmark.R17Fit

@[expose] public section

/-! E.17, risk tables by an analytic mesh, lower side, step 5: the weights of one row in the kernel: one lower
weight and five upper weights at each knot. -/
open Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 2000

def kZ (zc r : ℕ) : ℕ := up zc (up (up (up r r) (up r r)) (up (up r r) (up r r)))
def kE (zc f r : ℕ) : ℕ := Nat.add (up f (up r r)) (kZ zc r)
def kS (g₁ g₂ g₃ E de n e r a b : ℕ) : ℕ := Nat.sub (Nat.add (Nat.add (Nat.add a b) (Nat.mul de n))
  (Nat.succ (Nat.shiftRight (Nat.add (Nat.add (Nat.mul g₁ e) (Nat.mul g₂ (up r r))) (Nat.mul g₃ r)) 60))) E

/-- The constants of a row. -/
structure CL where
  (zc g₁ g₂ g₃ E de f h₁ h₂ hL c₃ c₄ e₁ e₂ e₃ e₄ e₅ e₆ : ℕ)

/-- The six weights at one knot. -/
def CL.w (o : CL) (n P p e r a b : ℕ) : ℕ → ℕ
  | 0 => Nat.shiftRight p 40
  | 1 => kw 10007 100 P (kS o.g₁ o.g₂ o.g₃ o.E o.de n e r a b)
  | 2 => kw 10002 100 P (kE o.zc o.f r)
  | 3 => kw o.c₃ 104 P (kH o.h₁ o.h₂ o.hL r e)
  | 4 => kw o.c₄ 104 P (kH o.h₁ o.h₂ o.hL r e)
  | _ => kw 10002 100 P (kZ o.zc r)

/-- The pass; in the five upper weights the last knot counts 31 times. -/
def lpL (zc g₁ g₂ g₃ E de f h₁ h₂ hL c₃ c₄ e₁ e₂ e₃ e₄ e₅ e₆ : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (n : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun P _ p _ e r a b W₀ W₁ W₂ W₃ W₄ W₅ S => k
      (pk W₀ (Nat.shiftRight p 40))
      (pk W₁ (kw 10007 100 (Nat.mul 31 P) (kS g₁ g₂ g₃ E de 0 e r a b)))
      (pk W₂ (kw 10002 100 (Nat.mul 31 P) (kE zc f r)))
      (pk W₃ (kw c₃ 104 (Nat.mul 31 P) (kH h₁ h₂ hL r e)))
      (pk W₄ (kw c₄ 104 (Nat.mul 31 P) (kH h₁ h₂ hL r e)))
      (pk W₅ (kw 10002 100 (Nat.mul 31 P) (kZ zc r)))
      (six S (Nat.shiftRight p 40)
        (kw 10007 100 (Nat.mul 31 P) (kS g₁ g₂ g₃ E de 0 e r a b))
        (kw 10002 100 (Nat.mul 31 P) (kE zc f r))
        (kw c₃ 104 (Nat.mul 31 P) (kH h₁ h₂ hL r e))
        (kw c₄ 104 (Nat.mul 31 P) (kH h₁ h₂ hL r e))
        (kw 10002 100 (Nat.mul 31 P) (kZ zc r))))
    (fun n ih P R p q e r a b W₀ W₁ W₂ W₃ W₄ W₅ S => ih (up P R) (up R e₃) (dn p q) (dn q e₆) (up e e₁) (up r e₂) (up a e₄) (up b e₅)
      (pk W₀ (Nat.shiftRight p 40))
      (pk W₁ (kw 10007 100 P (kS g₁ g₂ g₃ E de (Nat.succ n) e r a b)))
      (pk W₂ (kw 10002 100 P (kE zc f r)))
      (pk W₃ (kw c₃ 104 P (kH h₁ h₂ hL r e)))
      (pk W₄ (kw c₄ 104 P (kH h₁ h₂ hL r e)))
      (pk W₅ (kw 10002 100 P (kZ zc r)))
      (six S (Nat.shiftRight p 40)
        (kw 10007 100 P (kS g₁ g₂ g₃ E de (Nat.succ n) e r a b))
        (kw 10002 100 P (kE zc f r))
        (kw c₃ 104 P (kH h₁ h₂ hL r e))
        (kw c₄ 104 P (kH h₁ h₂ hL r e))
        (kw 10002 100 P (kZ zc r)))) n

def CL.lp (o : CL) := lpL o.zc o.g₁ o.g₂ o.g₃ o.E o.de o.f o.h₁ o.h₂ o.hL o.c₃ o.c₄ o.e₁ o.e₂ o.e₃ o.e₄ o.e₅ o.e₆
def CL.go (o : CL) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (n P R p q e r a b : ℕ) (W : ℕ → ℕ) (S : ℕ) : Bool :=
  o.lp k n P R p q e r a b (W 0) (W 1) (W 2) (W 3) (W 4) (W 5) S
theorem CL.go_zero (o : CL) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (P R p q e r a b : ℕ) (W : ℕ → ℕ) (S : ℕ) :
    o.go k 0 P R p q e r a b W S = k (pk (W 0) (o.w 0 (31*P) p e r a b 0)) (pk (W 1) (o.w 0 (31*P) p e r a b 1)) (pk (W 2) (o.w 0 (31*P) p e r a b 2))
      (pk (W 3) (o.w 0 (31*P) p e r a b 3)) (pk (W 4) (o.w 0 (31*P) p e r a b 4)) (pk (W 5) (o.w 0 (31*P) p e r a b 5))
      (six S (o.w 0 (31*P) p e r a b 0) (o.w 0 (31*P) p e r a b 1) (o.w 0 (31*P) p e r a b 2) (o.w 0 (31*P) p e r a b 3) (o.w 0 (31*P) p e r a b 4) (o.w 0 (31*P) p e r a b 5)) := rfl
theorem CL.go_succ (o : CL) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (n P R p q e r a b : ℕ) (W : ℕ → ℕ) (S : ℕ) :
    o.go k (n+1) P R p q e r a b W S = o.go k n (up P R) (up R o.e₃) (dn p q) (dn q o.e₆) (up e o.e₁) (up r o.e₂) (up a o.e₄) (up b o.e₅)
      (fun v => pk (W v) (o.w (n+1) P p e r a b v))
      (six S (o.w (n+1) P p e r a b 0) (o.w (n+1) P p e r a b 1) (o.w (n+1) P p e r a b 2) (o.w (n+1) P p e r a b 3) (o.w (n+1) P p e r a b 4) (o.w (n+1) P p e r a b 5)) := rfl

/-- What the constants bound. -/
structure CL.Ok (o : CL) (p : Par) (y z N : ℝ) : Prop where
  zc : 0.0315*2^60 ≤ (o.zc:ℝ)
  g₁ : 3.53*y*p.k*2^60 ≤ o.g₁
  g₂ : 3.5*y*p.k*2^60 ≤ o.g₂
  g₃ : 1.765*p.k*2^60 ≤ o.g₃
  E : (o.E:ℝ) ≤ p.k*(4*y+y^2+2+0.8*(N-1-z))*2^60
  de : 0.8*p.k*2^60 ≤ o.de
  f : 0.65*p.k*2^60 ≤ o.f
  h₁ : 1.765*p.k*Real.exp (y/2)*2^60 ≤ o.h₁
  h₂ : 0.65*p.k*Real.exp (-(y/2))*2^60 ≤ o.h₂
  hL : (o.hL:ℝ) ≤ 2*p.k*2^60
  c₃ : 10002*16*(1-p.l) ≤ o.c₃
  c₄ : 10002*16*p.l ≤ o.c₄
  e₁ : Real.exp (0.2/y)*2^60 ≤ o.e₁
  e₂ : Real.exp (-(0.2/y))*2^60 ≤ o.e₂
  e₃ : Real.exp (-(0.4/y)^2)*2^60 ≤ o.e₃
  e₄ : Real.exp (p.k₀*(0.4/y))*2^60 ≤ o.e₄
  e₅ : Real.exp (-(p.κ*(0.4/y)))*2^60 ≤ o.e₅
  e₆ : (o.e₆:ℝ) ≤ Real.exp (-(0.4/y)^2)*2^60

/-- What the running numbers bound at the knot `n`. -/
structure SL (p : Par) (y : ℝ) (n : ℤ) (P R p' q e r a b : ℕ) : Prop where
  P : 0.4*nd (kx y n)*(2^80/10^4) ≤ P
  R : Real.exp (-(0.4/y*kx y n+(0.4/y)^2/2))*2^60 ≤ R
  pl : (p':ℝ) ≤ 0.99988*(0.4*nd (kx y n)*y)*2^80
  ql : (q:ℝ) ≤ Real.exp (-(0.4/y*kx y n+(0.4/y)^2/2))*2^60
  e : Real.exp (kx y n/2)*2^60 ≤ e
  r : Real.exp (-(kx y n/2))*2^60 ≤ r
  a : p.k*p.c₀*Real.exp (-p.k₀*(y-kx y n))*2^60 ≤ a
  b : p.k*p.c₁*Real.exp (p.κ*(y-kx y n))*2^60 ≤ b

theorem nd_next (y : ℝ) (n : ℤ) : nd (kx y (n+1)) = nd (kx y n)*Real.exp (-(0.4/y*kx y n+(0.4/y)^2/2)) := by
  unfold nd
  rw [kx_next,mul_assoc,←Real.exp_add]
  congr 2
  ring

theorem SL.next {o : CL} {p : Par} {y z N : ℝ} (hp : p.Ok) (hy : 4.2 ≤ y) (h : o.Ok p y z N) {n : ℤ} {P R p' q e r a b : ℕ} (s : SL p y n P R p' q e r a b) :
    SL p y (n+1) (up P R) (up R o.e₃) (dn p' q) (dn q o.e₆) (up e o.e₁) (up r o.e₂) (up a o.e₄) (up b o.e₅) := by
  have k₁ := hp.k₁.le
  have c₀ := hp.c₀.le
  have c₁ := hp.c₁.le
  have y₀ : 0 ≤ y := by linarith only [hy]
  have n₀ := (nd_pos (kx y n)).le
  constructor
  · rw [nd_next,←mul_assoc];exact up_ok s.P s.R (by positivity) (by positivity) (Real.exp_pos _).le
  · refine le_trans (le_of_eq ?_) (up_ok s.R h.e₃ (Real.exp_pos _).le (by positivity) (Real.exp_pos _).le)
    rw [←Real.exp_add,kx_next];congr 2;ring
  · refine (dn_ok s.pl s.ql (by positivity)).trans (le_of_eq ?_)
    rw [nd_next];ring
  · refine (dn_ok s.ql h.e₆ (by positivity)).trans (le_of_eq ?_)
    rw [←Real.exp_add,kx_next];congr 2;ring
  · refine le_trans (le_of_eq ?_) (up_ok s.e h.e₁ (Real.exp_pos _).le (by positivity) (Real.exp_pos _).le)
    rw [←Real.exp_add,kx_next];congr 2;ring
  · refine le_trans (le_of_eq ?_) (up_ok s.r h.e₂ (Real.exp_pos _).le (by positivity) (Real.exp_pos _).le)
    rw [←Real.exp_add,kx_next];congr 2;ring
  · refine le_trans (le_of_eq ?_) (up_ok s.a h.e₄ (by positivity) (by positivity) (Real.exp_pos _).le)
    rw [mul_assoc (p.k*p.c₀) (Real.exp _) (Real.exp _),←Real.exp_add,kx_next];congr 3;ring
  refine le_trans (le_of_eq ?_) (up_ok s.b h.e₅ (by positivity) (by positivity) (Real.exp_pos _).le)
  rw [mul_assoc (p.k*p.c₁) (Real.exp _) (Real.exp _),←Real.exp_add,kx_next];congr 3;ring

/-- The six real weights. -/
def Par.OL (p : Par) (y : ℝ) (n : ℤ) : ℕ → ℝ
  | 0 => (1-1.2e-4)*(Pw y n*y^2)
  | 1 => 1.0007*(Pw y n*(y*p.gL y n))
  | 2 => 1.0002*(Pw y n*(y*p.eL y n))
  | 3 => 1.0002*(Pw y n*(y*p.hL y n))*(1-p.l)
  | 4 => 1.0002*(Pw y n*(y*p.hL y n))*p.l
  | _ => 1.0002*(Pw y n*(y*zL y n))
theorem Par.QL_eq (p : Par) (D : ℕ → ℕ → ℕ) (y : ℝ) (n : ℤ) (i : ℕ) : p.QL D y n i = ∑ q ∈ range 5, p.OL y n (q+1)*dg D (q+1) i := by
  simp only [sum_range_succ,sum_range_zero,Par.OL]
  unfold Par.QL
  ring

theorem kZ_ok {y : ℝ} {n : ℤ} {zc r : ℕ} (hz : 0.0315*2^60 ≤ (zc:ℝ)) (s : Real.exp (-(kx y n/2))*2^60 ≤ r) : zL y n*2^60 ≤ kZ zc r := by
  have p := Real.exp_pos (-(kx y n/2))
  have h₁ := up_ok s s p.le (by positivity) p.le
  have h₂ := up_ok h₁ h₁ (by positivity) (by positivity) (by positivity)
  have h₃ := up_ok h₂ h₂ (by positivity) (by positivity) (by positivity)
  have h₄ := up_ok (A:=0.0315) (a:=zc) (K:=2^60) hz h₃ (by norm_num) (by positivity) (by positivity)
  unfold kZ
  refine le_trans (le_of_eq ?_) h₄
  unfold zL Zf
  have : Real.exp (-4*kx y n) = Real.exp (-(kx y n/2))^8 := by rw [←Real.exp_nat_mul];congr 1;push_cast;ring
  rw [this];ring
theorem kE_ok {o : CL} {p : Par} {y z N : ℝ} (hp : p.Ok) (h : o.Ok p y z N) {n : ℤ} {r : ℕ} (s : Real.exp (-(kx y n/2))*2^60 ≤ r) : p.eL y n*2^60 ≤ kE o.zc o.f r := by
  have k₁ := hp.k₁.le
  have h₁ := up_ok h.f (up_ok s s (Real.exp_pos _).le (by positivity) (Real.exp_pos _).le) (by positivity) (by positivity) (by positivity)
  have h₂ := kZ_ok h.zc s
  unfold kE
  rw [Nat.add_eq,Nat.cast_add]
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
  unfold Par.eL EL hC zL
  have : Real.exp (-kx y n) = Real.exp (-(kx y n/2))*Real.exp (-(kx y n/2)) := by rw [←Real.exp_add];congr 1;ring
  rw [this];ring

theorem kHL_ok {o : CL} {p : Par} {y z N : ℝ} (h : o.Ok p y z N) (hp : p.Ok) {n : ℤ} {e r : ℕ} (s : Real.exp (kx y n/2)*2^60 ≤ e)
    (s' : Real.exp (-(kx y n/2))*2^60 ≤ r) : p.hL y n*2^60 ≤ kH o.h₁ o.h₂ o.hL r e := by
  have k₁ := hp.k₁.le
  have h₁ := mul_le_mul h.h₁ s' (by positivity) (Nat.cast_nonneg _)
  have h₂ := mul_le_mul h.h₂ s (by positivity) (Nat.cast_nonneg _)
  have h₃ : (1.765*p.k*Real.exp (y/2)*Real.exp (-(kx y n/2))+0.65*p.k*Real.exp (-(y/2))*Real.exp (kx y n/2))*2^60 ≤
      (Nat.succ (Nat.shiftRight (Nat.add (Nat.mul o.h₁ r) (Nat.mul o.h₂ e)) 60):ℕ) := by
    refine succ_shr ?_
    rw [Nat.add_eq,Nat.mul_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    linarith only [h₁,h₂]
  unfold kH
  refine le_trans ?_ (sub_real _ _)
  have e₁ : Real.exp ((y-kx y n)/2) = Real.exp (y/2)*Real.exp (-(kx y n/2)) := by rw [←Real.exp_add];congr 1;ring
  have e₃ : Real.exp (-((y-kx y n)/2)) = Real.exp (-(y/2))*Real.exp (kx y n/2) := by rw [←Real.exp_add];congr 1;ring
  unfold Par.hL Hx hA
  rw [e₁,e₃]
  linarith only [h₃,h.hL]

theorem kS_ok {o : CL} {p : Par} {y z N : ℝ} (hy : 4.2 ≤ y) (h : o.Ok p y z N) (hp : p.Ok) {n : ℤ} {P R p' q e r a b j : ℕ} (s : SL p y n P R p' q e r a b)
    (hj : (n:ℝ) = N-1-z-j) : p.gL y n*2^60 ≤ kS o.g₁ o.g₂ o.g₃ o.E o.de j e r a b := by
  have k₁ := hp.k₁.le
  have y₀ : 0 < y := by linarith only [hy]
  have h₁ := mul_le_mul h.g₁ s.e (by positivity) (Nat.cast_nonneg _)
  have h₂ := mul_le_mul h.g₂ (up_ok s.r s.r (Real.exp_pos _).le (by positivity) (Real.exp_pos _).le) (by positivity) (Nat.cast_nonneg _)
  have h₃ := mul_le_mul h.g₃ s.r (by positivity) (Nat.cast_nonneg _)
  have h₄ : (3.53*y*p.k*Real.exp (kx y n/2)+3.5*y*p.k*(Real.exp (-(kx y n/2))*Real.exp (-(kx y n/2)))+1.765*p.k*Real.exp (-(kx y n/2)))*2^60 ≤
      (Nat.succ (Nat.shiftRight (Nat.add (Nat.add (Nat.mul o.g₁ e) (Nat.mul o.g₂ (up r r))) (Nat.mul o.g₃ r)) 60):ℕ) := by
    refine succ_shr ?_
    simp only [Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul]
    linarith only [h₁,h₂,h₃]
  unfold kS
  refine le_trans ?_ (sub_real _ _)
  have h₅ := mul_le_mul_of_nonneg_right h.de (Nat.cast_nonneg (α:=ℝ) j)
  generalize Nat.succ (Nat.shiftRight (Nat.add (Nat.add (Nat.mul o.g₁ e) (Nat.mul o.g₂ (up r r))) (Nat.mul o.g₃ r)) 60) = X at *
  have c₂ : ((Nat.add (Nat.add (Nat.add a b) (Nat.mul o.de j)) X:ℕ):ℝ) = a+b+o.de*j+X := by simp only [Nat.add_eq,Nat.mul_eq];push_cast;rfl
  rw [c₂]
  have e₂ : Real.exp (-kx y n) = Real.exp (-(kx y n/2))*Real.exp (-(kx y n/2)) := by rw [←Real.exp_add];congr 1;ring
  have e₄ : 2*y*kx y n = y^2+0.8*n := by unfold kx;field_simp;(try ring)
  have e₅ : p.gL y n = p.k*p.c₀*Real.exp (-p.k₀*(y-kx y n))+p.k*p.c₁*Real.exp (p.κ*(y-kx y n))+
      (3.53*y*p.k*Real.exp (kx y n/2)+3.5*y*p.k*(Real.exp (-(kx y n/2))*Real.exp (-(kx y n/2)))+1.765*p.k*Real.exp (-(kx y n/2)))-p.k*(4*y+y^2+2+0.8*n) := by
    unfold Par.gL «GL» Sx hB hD
    rw [e₂]
    linear_combination -p.k*e₄
  rw [e₅,hj]
  linarith only [h₄,h₅,s.a,s.b,h.E]

/-- The direction of the bound of a slot. -/
def Bd (q : ℕ) (x : ℝ) (w : ℕ) : Prop := if q = 0 then (w:ℝ) ≤ x else x ≤ w

theorem weightsL_ok {o : CL} {p : Par} {y z N g : ℝ} (hy : 4.2 ≤ y) (h : o.Ok p y z N) (hp : p.Ok) {n : ℤ} {P R p' q e r a b j P' : ℕ} (s : SL p y n P R p' q e r a b)
    (hj : (n:ℝ) = N-1-z-j) (g₀ : 0 ≤ g) (hP : g*P = P') (v : ℕ) : Bd v ((if v = 0 then 1 else g)*p.OL y n v*2^40) (o.w j P' p' e r a b v) := by
  have y₀ : 0 < y := by linarith only [hy]
  have G₀ := Par.gL_nonneg hp hy n
  have H₀ := Par.hL_nonneg hp y n
  have E₀ := Par.eL_nonneg hp y n
  have Z₀ := zL_nonneg y n
  have P₀ := (nd_pos (kx y n)).le
  have l₀ := hp.l₀
  have l₁ := sub_nonneg.mpr hp.l₁
  have hG := kS_ok hy h hp s hj
  have hH := kHL_ok h hp s.e s.r
  have hE := kE_ok hp h s.r
  have hZ := kZ_ok h.zc s.r
  have hP' : g*(0.4*nd (kx y n))*(2^80/10^4) ≤ P' := by
    rw [←hP]
    linarith only [mul_le_mul_of_nonneg_left s.P g₀]
  have pw : Pw y n*y = 0.4*nd (kx y n) := by unfold Pw;field_simp
  have pw' (X : ℝ) : Pw y n*(y*X) = 0.4*nd (kx y n)*X := by rw [←mul_assoc,pw]
  unfold Bd CL.w
  match v with
  | 0 =>
    rw [if_pos rfl,if_pos rfl]
    refine (shr_lo _ _).trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine s.pl.trans (le_of_eq ?_)
    simp only [Par.OL]
    rw [pow_two,pw'];ring
  | 1 =>
    rw [if_neg (by norm_num),if_neg (by norm_num)]
    exact kw_ok (C:=10007) (by norm_num) hP' hG (by positivity) G₀ (by norm_num) (by rw [←pw];simp only [Par.OL];ring)
  | 2 =>
    rw [if_neg (by norm_num),if_neg (by norm_num)]
    exact kw_ok (C:=10002) (by norm_num) hP' hE (by positivity) E₀ (by norm_num) (by rw [←pw];simp only [Par.OL];ring)
  | 3 =>
    rw [if_neg (by norm_num),if_neg (by norm_num)]
    exact kw_ok h.c₃ hP' hH (by positivity) H₀ (by positivity) (by rw [←pw];simp only [Par.OL];ring)
  | 4 =>
    rw [if_neg (by norm_num),if_neg (by norm_num)]
    exact kw_ok h.c₄ hP' hH (by positivity) H₀ (by positivity) (by rw [←pw];simp only [Par.OL];ring)
  | v+5 =>
    rw [if_neg (by omega),if_neg (by omega)]
    exact kw_ok (C:=10002) (by norm_num) hP' hZ (by positivity) Z₀ (by norm_num) (by change g*(1.0002*(Pw y n*(y*zL y n)))*2^40*2^100 = _;rw [←pw];ring)

/-- The pass gives packed weights. -/
theorem goL_ok {o : CL} {p : Par} {y z N : ℝ} (hy : 4.2 ≤ y) (h : o.Ok p y z N) (hp : p.Ok) {k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} :
    ∀ (j : ℕ) {n : ℤ} {P R p' q e r a b : ℕ} (W : ℕ → ℕ) (S : ℕ), SL p y n P R p' q e r a b → (n:ℝ) = N-1-z-j → o.go k j P R p' q e r a b W S = true →
    ∃ w : ℕ → ℕ → ℕ, (∀ v i, i ≤ j → Bd v ((if v = 0 then 1 else if i = j then 31 else 1)*p.OL y (n+i) v*2^40) (w v i)) ∧
      ∃ F : ℕ → ℕ, (∀ v, F v = W v*B96^(j+1)+∑ i ∈ range (j+1), w v i*B96^(j-i)) ∧
      k (F 0) (F 1) (F 2) (F 3) (F 4) (F 5) (S+∑ v ∈ range 6, ∑ i ∈ range (j+1), w v i) = true
  | 0,n,P,R,p',q,e,r,a,b,W,S,s,hj,H => by
    rw [CL.go_zero,six_eq] at H
    refine ⟨fun v _ => o.w 0 (31*P) p' e r a b v,fun v i hi => ?_,fun v => pk (W v) (o.w 0 (31*P) p' e r a b v),fun v => ?_,?_⟩
    · obtain rfl : i = 0 := Nat.le_zero.mp hi
      rw [if_pos (rfl : 0 = 0),Nat.cast_zero,add_zero]
      exact weightsL_ok hy h hp s hj (by norm_num) (by push_cast;ring) v
    · simp [pk_eq]
    simpa only [sum_range_one] using! H
  | j+1,n,P,R,p',q,e,r,a,b,W,S,s,hj,H => by
    rw [CL.go_succ,six_eq] at H
    obtain ⟨w,hw,F,hF,hk⟩ := goL_ok hy h hp j _ _ (s.next hp hy h) (by push_cast at hj ⊢;linarith only [hj]) H
    refine ⟨fun v i => Nat.casesOn i (o.w (j+1) P p' e r a b v) (fun i => w v i),fun v i hi => ?_,F,fun v => ?_,?_⟩
    · cases i with
      | zero =>
        rw [if_neg (show ¬(0 = j+1) by omega),Nat.cast_zero,add_zero]
        exact weightsL_ok hy h hp s hj zero_le_one (one_mul _) v
      | succ i =>
        have := hw v i (by omega)
        have e : n+1+(i:ℤ) = n+((i+1:ℕ):ℤ) := by push_cast;ring
        rw [e] at this
        simp only [Nat.succ_eq_add_one,Nat.add_right_cancel_iff] at this ⊢
        exact this
    · rw [hF v,pk_eq,sum_range_succ' _ (j+1)]
      simp only [Nat.sub_zero,Nat.add_sub_add_right]
      change _ = _+(_+o.w (j+1) P p' e r a b v*_)
      ring
    have e : ∑ v ∈ range 6, ∑ i ∈ range (j+1+1), (Nat.casesOn i (o.w (j+1) P p' e r a b v) (fun i => w v i):ℕ) =
        ∑ v ∈ range 6, o.w (j+1) P p' e r a b v+∑ v ∈ range 6, ∑ i ∈ range (j+1), w v i := by
      rw [←sum_add_distrib]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_range_succ' _ (j+1)]
      exact add_comm _ _
    rw [e,←add_assoc]
    exact hk

end Wits.Gaussian.V14.R17
end
