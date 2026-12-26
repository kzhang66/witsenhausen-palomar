/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17UpCell
public import WitsBenchmark.EB_M

@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 13: the weights of one row in the kernel. One pass over the
knots with six geometric sequences; every number is an upper bound in units of `2^-60`. -/
open Set Filter Topology Finset
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 2000

def up (a b : ℕ) : ℕ := Nat.succ (Nat.shiftRight (Nat.mul a b) 60)
def kA (yS al p : ℕ) : ℕ := Nat.add yS (up al (up p p))
def kG (b₁ b₂ b₃ E L de n p r a b : ℕ) : ℕ := Nat.sub (Nat.add (Nat.add (Nat.add a b) E)
  (Nat.succ (Nat.shiftRight (Nat.add (Nat.add (Nat.mul b₁ r) (Nat.mul b₂ (up p p))) (Nat.mul b₃ p)) 60))) (Nat.add L (Nat.mul de n))
def kH (h₁ h₂ hL p r : ℕ) : ℕ := Nat.sub (Nat.succ (Nat.shiftRight (Nat.add (Nat.mul h₁ p) (Nat.mul h₂ r)) 60)) hL
def kw (c s a b : ℕ) : ℕ := Nat.succ (Nat.shiftRight (Nat.mul (Nat.mul a b) c) s)
def kx2 (c d a b h : ℕ) : ℕ := Nat.succ (Nat.shiftRight (Nat.mul (Nat.add (Nat.mul a c) (Nat.mul b d)) h) 104)
def pk (W w : ℕ) : ℕ := Nat.add (Nat.shiftLeft W 96) w
def six (a b c d e f g : ℕ) : ℕ := Nat.add (Nat.add (Nat.add a (Nat.add b c)) (Nat.add d e)) (Nat.add f g)

/-- The constants of a row. -/
structure Co where
  (yS al b₁ b₂ b₃ E L de h₁ h₂ hL c₃ c₄ d₄ c₅ e₁ e₂ e₃ e₄ e₅ : ℕ)

/-- The six weights at one knot. -/
def Co.w (o : Co) (n P p r a b : ℕ) : ℕ → ℕ
  | 0 => kw 10001 100 (up P (kA o.yS o.al p)) (kA o.yS o.al p)
  | 1 => kw 20014 100 (up P (kA o.yS o.al p)) (kG o.b₁ o.b₂ o.b₃ o.E o.L o.de n p r a b)
  | 2 => kw 10012 100 (up P (kG o.b₁ o.b₂ o.b₃ o.E o.L o.de n p r a b)) (kG o.b₁ o.b₂ o.b₃ o.E o.L o.de n p r a b)
  | 3 => kw o.c₃ 104 (up P (kA o.yS o.al p)) (kH o.h₁ o.h₂ o.hL p r)
  | 4 => kx2 o.c₄ o.d₄ (up P (kA o.yS o.al p)) (up P (kG o.b₁ o.b₂ o.b₃ o.E o.L o.de n p r a b)) (kH o.h₁ o.h₂ o.hL p r)
  | _ => kw o.c₅ 104 (up P (kG o.b₁ o.b₂ o.b₃ o.E o.L o.de n p r a b)) (kH o.h₁ o.h₂ o.hL p r)

/-- The pass; the last knot counts 31 times. -/
def lp (yS al b₁ b₂ b₃ E L de h₁ h₂ hL c₃ c₄ d₄ c₅ e₁ e₂ e₃ e₄ e₅ : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (n : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun P _ p r a b W₀ W₁ W₂ W₃ W₄ W₅ S => k
      (pk W₀ (kw 10001 100 (up (Nat.mul 31 P) (kA yS al p)) (kA yS al p)))
      (pk W₁ (kw 20014 100 (up (Nat.mul 31 P) (kA yS al p)) (kG b₁ b₂ b₃ E L de 0 p r a b)))
      (pk W₂ (kw 10012 100 (up (Nat.mul 31 P) (kG b₁ b₂ b₃ E L de 0 p r a b)) (kG b₁ b₂ b₃ E L de 0 p r a b)))
      (pk W₃ (kw c₃ 104 (up (Nat.mul 31 P) (kA yS al p)) (kH h₁ h₂ hL p r)))
      (pk W₄ (kx2 c₄ d₄ (up (Nat.mul 31 P) (kA yS al p)) (up (Nat.mul 31 P) (kG b₁ b₂ b₃ E L de 0 p r a b)) (kH h₁ h₂ hL p r)))
      (pk W₅ (kw c₅ 104 (up (Nat.mul 31 P) (kG b₁ b₂ b₃ E L de 0 p r a b)) (kH h₁ h₂ hL p r)))
      (six S (kw 10001 100 (up (Nat.mul 31 P) (kA yS al p)) (kA yS al p))
        (kw 20014 100 (up (Nat.mul 31 P) (kA yS al p)) (kG b₁ b₂ b₃ E L de 0 p r a b))
        (kw 10012 100 (up (Nat.mul 31 P) (kG b₁ b₂ b₃ E L de 0 p r a b)) (kG b₁ b₂ b₃ E L de 0 p r a b))
        (kw c₃ 104 (up (Nat.mul 31 P) (kA yS al p)) (kH h₁ h₂ hL p r))
        (kx2 c₄ d₄ (up (Nat.mul 31 P) (kA yS al p)) (up (Nat.mul 31 P) (kG b₁ b₂ b₃ E L de 0 p r a b)) (kH h₁ h₂ hL p r))
        (kw c₅ 104 (up (Nat.mul 31 P) (kG b₁ b₂ b₃ E L de 0 p r a b)) (kH h₁ h₂ hL p r))))
    (fun n ih P R p r a b W₀ W₁ W₂ W₃ W₄ W₅ S => ih (up P R) (up R e₃) (up p e₁) (up r e₂) (up a e₄) (up b e₅)
      (pk W₀ (kw 10001 100 (up P (kA yS al p)) (kA yS al p)))
      (pk W₁ (kw 20014 100 (up P (kA yS al p)) (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b)))
      (pk W₂ (kw 10012 100 (up P (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b)) (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b)))
      (pk W₃ (kw c₃ 104 (up P (kA yS al p)) (kH h₁ h₂ hL p r)))
      (pk W₄ (kx2 c₄ d₄ (up P (kA yS al p)) (up P (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b)) (kH h₁ h₂ hL p r)))
      (pk W₅ (kw c₅ 104 (up P (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b)) (kH h₁ h₂ hL p r)))
      (six S (kw 10001 100 (up P (kA yS al p)) (kA yS al p))
        (kw 20014 100 (up P (kA yS al p)) (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b))
        (kw 10012 100 (up P (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b)) (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b))
        (kw c₃ 104 (up P (kA yS al p)) (kH h₁ h₂ hL p r))
        (kx2 c₄ d₄ (up P (kA yS al p)) (up P (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b)) (kH h₁ h₂ hL p r))
        (kw c₅ 104 (up P (kG b₁ b₂ b₃ E L de (Nat.succ n) p r a b)) (kH h₁ h₂ hL p r)))) n

def Co.lp (o : Co) := R17.lp o.yS o.al o.b₁ o.b₂ o.b₃ o.E o.L o.de o.h₁ o.h₂ o.hL o.c₃ o.c₄ o.d₄ o.c₅ o.e₁ o.e₂ o.e₃ o.e₄ o.e₅

/-- The same pass with functions of the slot. -/
def Co.go (o : Co) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (n P R p r a b : ℕ) (W : ℕ → ℕ) (S : ℕ) : Bool :=
  o.lp k n P R p r a b (W 0) (W 1) (W 2) (W 3) (W 4) (W 5) S
theorem Co.go_zero (o : Co) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (P R p r a b : ℕ) (W : ℕ → ℕ) (S : ℕ) :
    o.go k 0 P R p r a b W S = k (pk (W 0) (o.w 0 (31*P) p r a b 0)) (pk (W 1) (o.w 0 (31*P) p r a b 1)) (pk (W 2) (o.w 0 (31*P) p r a b 2))
      (pk (W 3) (o.w 0 (31*P) p r a b 3)) (pk (W 4) (o.w 0 (31*P) p r a b 4)) (pk (W 5) (o.w 0 (31*P) p r a b 5))
      (six S (o.w 0 (31*P) p r a b 0) (o.w 0 (31*P) p r a b 1) (o.w 0 (31*P) p r a b 2) (o.w 0 (31*P) p r a b 3) (o.w 0 (31*P) p r a b 4) (o.w 0 (31*P) p r a b 5)) := rfl
theorem Co.go_succ (o : Co) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (n P R p r a b : ℕ) (W : ℕ → ℕ) (S : ℕ) :
    o.go k (n+1) P R p r a b W S = o.go k n (up P R) (up R o.e₃) (up p o.e₁) (up r o.e₂) (up a o.e₄) (up b o.e₅)
      (fun q => pk (W q) (o.w (n+1) P p r a b q))
      (six S (o.w (n+1) P p r a b 0) (o.w (n+1) P p r a b 1) (o.w (n+1) P p r a b 2) (o.w (n+1) P p r a b 3) (o.w (n+1) P p r a b 4) (o.w (n+1) P p r a b 5)) := rfl

theorem six_eq (S : ℕ) (w : ℕ → ℕ) : six S (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) = S+∑ q ∈ range 6, w q := by
  simp only [sum_range_succ,sum_range_zero]
  change S+(w 0+w 1)+(w 2+w 3)+(w 4+w 5) = _
  ring
theorem pk_eq (W w : ℕ) : pk W w = W*B96+w := by
  unfold pk
  rw [shl96]
  rfl

/-! ### Rounding -/
theorem up_ok {A B K : ℝ} {a b : ℕ} (hA : A*K ≤ a) (hB : B*2^60 ≤ b) (A₀ : 0 ≤ A) (K₀ : 0 ≤ K) (B₀ : 0 ≤ B) : A*B*K ≤ up a b := by
  have h₁ := shr_hi (Nat.mul a b) 60
  rw [show ((Nat.mul a b:ℕ):ℝ) = a*b from Nat.cast_mul a b,div_le_iff₀ (by positivity)] at h₁
  have h₂ := mul_le_mul hA hB (by positivity) (Nat.cast_nonneg a)
  unfold up
  rw [Nat.cast_succ]
  refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 2^60 by positivity)
  linarith only [h₁,h₂]
theorem succ_shr {X : ℝ} {x s : ℕ} (h : X*2^s ≤ x) : X ≤ (Nat.succ (Nat.shiftRight x s):ℕ) := by
  have h₁ := shr_hi x s
  rw [Nat.cast_succ]
  exact (le_div_iff₀ (by positivity)).mpr h |>.trans h₁

/-- What the constants bound. -/
structure Co.Ok (o : Co) (p : Par) (y z N : ℝ) : Prop where
  yS : y*2^60 ≤ o.yS
  al : 0.65*p.k*Real.exp (-y)*2^60 ≤ o.al
  b₁ : 3.53*y*p.k*Real.exp (y/2)*2^60 ≤ o.b₁
  b₂ : 3.5*y*p.k*Real.exp (-y)*2^60 ≤ o.b₂
  b₃ : 1.765*p.k*Real.exp (-(y/2))*2^60 ≤ o.b₃
  E : 0.8*p.k*(N-1-z)*2^60 ≤ o.E
  L : (o.L:ℝ) ≤ p.k*(4*y+y^2+2)*2^60
  de : (o.de:ℝ) ≤ 0.8*p.k*2^60
  h₁ : 1.765*p.k*2^60 ≤ o.h₁
  h₂ : 0.65*p.k*2^60 ≤ o.h₂
  hL : (o.hL:ℝ) ≤ 2*p.k*2^60
  c₃ : 20004*16*(1-p.l) ≤ o.c₃
  c₄ : 20004*16*p.l ≤ o.c₄
  d₄ : 20016*16*(1-p.l) ≤ o.d₄
  c₅ : 20016*16*p.l ≤ o.c₅
  e₁ : Real.exp (0.2/y)*2^60 ≤ o.e₁
  e₂ : Real.exp (-(0.2/y))*2^60 ≤ o.e₂
  e₃ : Real.exp (-(0.4/y)^2)*2^60 ≤ o.e₃
  e₄ : Real.exp (-(p.k₀*(0.4/y)))*2^60 ≤ o.e₄
  e₅ : Real.exp (p.κ*(0.4/y))*2^60 ≤ o.e₅

/-- What the running numbers bound at the knot `n`. -/
structure St (p : Par) (y : ℝ) (n : ℤ) (P R e r a b : ℕ) : Prop where
  P : Pw y n*(2^80/10^4) ≤ P
  R : Real.exp (-(0.4/y*kx y n+(0.4/y)^2/2))*2^60 ≤ R
  e : Real.exp (kx y n/2)*2^60 ≤ e
  r : Real.exp (-(kx y n/2))*2^60 ≤ r
  a : p.k*p.c₀*Real.exp (-p.k₀*kx y n)*2^60 ≤ a
  b : p.k*p.c₁*Real.exp (p.κ*kx y n)*2^60 ≤ b

theorem kx_next (y : ℝ) (n : ℤ) : kx y (n+1) = kx y n+0.4/y := by unfold kx;push_cast;ring
theorem Pw_next (y : ℝ) (n : ℤ) : Pw y (n+1) = Pw y n*Real.exp (-(0.4/y*kx y n+(0.4/y)^2/2)) := by
  unfold Pw nd
  rw [kx_next,mul_assoc,mul_assoc,←Real.exp_add]
  congr 3
  ring

theorem St.next {o : Co} {p : Par} {y z N : ℝ} (hp : p.Ok) (hy : 4.2 ≤ y) (h : o.Ok p y z N) {n : ℤ} {P R e r a b : ℕ} (s : St p y n P R e r a b) :
    St p y (n+1) (up P R) (up R o.e₃) (up e o.e₁) (up r o.e₂) (up a o.e₄) (up b o.e₅) := by
  have k₁ := hp.k₁.le
  have c₀ := hp.c₀.le
  have c₁ := hp.c₁.le
  constructor
  · rw [Pw_next];exact up_ok s.P s.R (Pw_nonneg hy n) (by positivity) (Real.exp_pos _).le
  · refine le_trans (le_of_eq ?_) (up_ok s.R h.e₃ (Real.exp_pos _).le (by positivity) (Real.exp_pos _).le)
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
def Par.Om (p : Par) (y : ℝ) (n : ℤ) : ℕ → ℝ
  | 0 => 1.0001*(Pw y n*(p.A y n*p.A y n))
  | 1 => 2*1.0007*(Pw y n*(p.A y n*p.G y n))
  | 2 => 1.0012*(Pw y n*(p.G y n*p.G y n))
  | 3 => 2*1.0002*(Pw y n*(p.A y n*p.H y n))*(1-p.l)
  | 4 => 2*1.0002*(Pw y n*(p.A y n*p.H y n))*p.l+2*1.0008*(Pw y n*(p.G y n*p.H y n))*(1-p.l)
  | _ => 2*1.0008*(Pw y n*(p.G y n*p.H y n))*p.l
theorem Par.Q_eq (p : Par) (D : ℕ → ℕ → ℕ) (y : ℝ) (n : ℤ) (i : ℕ) : p.Q D y n i = ∑ q ∈ range 6, p.Om y n q*dg D q i := by
  simp only [sum_range_succ,sum_range_zero,Par.Om]
  unfold Par.Q
  ring
theorem Par.Om_nonneg {p : Par} (o : p.Ok) {y : ℝ} (hy : 4.2 ≤ y) (n : ℤ) (q : ℕ) : 0 ≤ p.Om y n q := by
  have := Pw_nonneg hy n
  have := Par.A_nonneg o hy n
  have := Par.G_nonneg o hy n
  have := Par.H_nonneg o y n
  have := o.l₀
  have := sub_nonneg.mpr o.l₁
  unfold Par.Om
  split <;> positivity

theorem kA_ok {o : Co} {p : Par} {y z N : ℝ} (hp : p.Ok) (h : o.Ok p y z N) {n : ℤ} {e : ℕ} (s : Real.exp (kx y n/2)*2^60 ≤ e) :
    p.A y n*2^60 ≤ kA o.yS o.al e := by
  have k₁ := hp.k₁.le
  have h₁ := up_ok s s (Real.exp_pos _).le (by positivity) (Real.exp_pos _).le
  have h₂ := up_ok h.al h₁ (by positivity) (by positivity) (by positivity)
  unfold kA
  rw [Nat.add_eq,Nat.cast_add]
  refine le_trans (le_of_eq ?_) (add_le_add h.yS h₂)
  unfold Par.A Ax hC
  have : Real.exp (-(y-kx y n)) = Real.exp (-y)*(Real.exp (kx y n/2)*Real.exp (kx y n/2)) := by
    rw [←Real.exp_add,←Real.exp_add];congr 1;ring
  rw [this]
  ring

theorem kH_ok {o : Co} {p : Par} {y z N : ℝ} (h : o.Ok p y z N) (hp : p.Ok) {n : ℤ} {e r : ℕ} (s : Real.exp (kx y n/2)*2^60 ≤ e)
    (s' : Real.exp (-(kx y n/2))*2^60 ≤ r) : p.H y n*2^60 ≤ kH o.h₁ o.h₂ o.hL e r := by
  have k₁ := hp.k₁.le
  have h₁ := mul_le_mul h.h₁ s (by positivity) (Nat.cast_nonneg _)
  have h₂ := mul_le_mul h.h₂ s' (by positivity) (Nat.cast_nonneg _)
  have h₃ : (1.765*p.k*Real.exp (kx y n/2)+0.65*p.k*Real.exp (-(kx y n/2)))*2^60 ≤ (Nat.succ (Nat.shiftRight (Nat.add (Nat.mul o.h₁ e) (Nat.mul o.h₂ r)) 60):ℕ) := by
    refine succ_shr ?_
    rw [Nat.add_eq,Nat.mul_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    linarith only [h₁,h₂]
  unfold kH
  refine le_trans ?_ (sub_real _ _)
  unfold Par.H Hx hA
  linarith only [h₃,h.hL]

theorem kG_ok {o : Co} {p : Par} {y z N : ℝ} (hy : 4.2 ≤ y) (h : o.Ok p y z N) (hp : p.Ok) {n : ℤ} {P R e r a b j : ℕ} (s : St p y n P R e r a b)
    (hj : (n:ℝ) = N-1-z-j) : p.G y n*2^60 ≤ kG o.b₁ o.b₂ o.b₃ o.E o.L o.de j e r a b := by
  have k₁ := hp.k₁.le
  have y₀ : 0 < y := by linarith only [hy]
  have h₁ := mul_le_mul h.b₁ s.r (by positivity) (Nat.cast_nonneg _)
  have h₂ := mul_le_mul h.b₂ (up_ok s.e s.e (Real.exp_pos _).le (by positivity) (Real.exp_pos _).le) (by positivity) (Nat.cast_nonneg _)
  have h₃ := mul_le_mul h.b₃ s.e (by positivity) (Nat.cast_nonneg _)
  have h₄ : (3.53*y*p.k*Real.exp (y/2)*Real.exp (-(kx y n/2))+3.5*y*p.k*Real.exp (-y)*(Real.exp (kx y n/2)*Real.exp (kx y n/2))+
      1.765*p.k*Real.exp (-(y/2))*Real.exp (kx y n/2))*2^60 ≤
      (Nat.succ (Nat.shiftRight (Nat.add (Nat.add (Nat.mul o.b₁ r) (Nat.mul o.b₂ (up e e))) (Nat.mul o.b₃ e)) 60):ℕ) := by
    refine succ_shr ?_
    simp only [Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul]
    linarith only [h₁,h₂,h₃]
  unfold kG
  refine le_trans ?_ (sub_real _ _)
  have h₅ := mul_le_mul_of_nonneg_right h.de (Nat.cast_nonneg (α:=ℝ) j)
  have c₁ : ((Nat.add o.L (Nat.mul o.de j):ℕ):ℝ) = o.L+o.de*j := by rw [Nat.add_eq,Nat.mul_eq];push_cast;rfl
  generalize Nat.succ (Nat.shiftRight (Nat.add (Nat.add (Nat.mul o.b₁ r) (Nat.mul o.b₂ (up e e))) (Nat.mul o.b₃ e)) 60) = X at *
  have c₂ : ((Nat.add (Nat.add (Nat.add a b) o.E) X:ℕ):ℝ) = a+b+o.E+X := by simp only [Nat.add_eq];push_cast;rfl
  rw [c₁,c₂]
  have e₁ : Real.exp ((y-kx y n)/2) = Real.exp (y/2)*Real.exp (-(kx y n/2)) := by rw [←Real.exp_add];congr 1;ring
  have e₂ : Real.exp (-(y-kx y n)) = Real.exp (-y)*(Real.exp (kx y n/2)*Real.exp (kx y n/2)) := by rw [←Real.exp_add,←Real.exp_add];congr 1;ring
  have e₃ : Real.exp (-((y-kx y n)/2)) = Real.exp (-(y/2))*Real.exp (kx y n/2) := by rw [←Real.exp_add];congr 1;ring
  have e₄ : 2*y*(y-kx y n) = y^2-0.8*n := by unfold kx;field_simp;(try ring)
  have e₅ : p.G y n = p.k*p.c₀*Real.exp (-p.k₀*kx y n)+p.k*p.c₁*Real.exp (p.κ*kx y n)+
      (3.53*y*p.k*Real.exp (y/2)*Real.exp (-(kx y n/2))+3.5*y*p.k*Real.exp (-y)*(Real.exp (kx y n/2)*Real.exp (kx y n/2))+
      1.765*p.k*Real.exp (-(y/2))*Real.exp (kx y n/2))+0.8*p.k*n-p.k*(4*y+y^2+2) := by
    unfold Par.G Gx Sx hB hD
    rw [e₁,e₂,e₃]
    linear_combination -p.k*e₄
  rw [e₅,hj]
  linarith only [h₄,h₅,s.a,s.b,h.E,h.L]

theorem kw_ok {C X Y : ℝ} {c s a b : ℕ} {K : ℝ} (hc : C ≤ c) (hX : X*K ≤ a) (hY : Y*2^60 ≤ b) (X₀ : 0 ≤ X*K) (Y₀ : 0 ≤ Y) (C₀ : 0 ≤ C) {U : ℝ}
    (hU : U*2^s = X*K*(Y*2^60)*C) : U ≤ kw c s a b := by
  unfold kw
  refine succ_shr ?_
  rw [Nat.mul_eq,Nat.mul_eq,Nat.cast_mul,Nat.cast_mul,hU]
  exact mul_le_mul (mul_le_mul hX hY (by positivity) (Nat.cast_nonneg _)) hc C₀ (by positivity)

theorem weights_ok {o : Co} {p : Par} {y z N g : ℝ} (hy : 4.2 ≤ y) (h : o.Ok p y z N) (hp : p.Ok) {n : ℤ} {P R e r a b j P' : ℕ} (s : St p y n P R e r a b)
    (hj : (n:ℝ) = N-1-z-j) (g₀ : 0 ≤ g) (hP : g*P = P') (q : ℕ) : g*p.Om y n q*2^40 ≤ o.w j P' e r a b q := by
  have A₀ := Par.A_nonneg hp hy n
  have G₀ := Par.G_nonneg hp hy n
  have H₀ := Par.H_nonneg hp y n
  have P₀ := Pw_nonneg hy n
  have l₀ := hp.l₀
  have l₁ := sub_nonneg.mpr hp.l₁
  have hA := kA_ok hp h s.e
  have hG := kG_ok hy h hp s hj
  have hH := kH_ok h hp s.e s.r
  have hP' : g*Pw y n*(2^80/10^4) ≤ P' := by
    rw [←hP]
    linarith only [mul_le_mul_of_nonneg_left s.P g₀]
  have hPA := up_ok hP' hA (mul_nonneg g₀ P₀) (by positivity) A₀
  have hPG := up_ok hP' hG (mul_nonneg g₀ P₀) (by positivity) G₀
  unfold Co.w
  match q with
  | 0 => exact kw_ok (C:=10001) (by norm_num) hPA hA (by positivity) A₀ (by norm_num) (by simp only [Par.Om];ring)
  | 1 => exact kw_ok (C:=20014) (by norm_num) hPA hG (by positivity) G₀ (by norm_num) (by simp only [Par.Om];ring)
  | 2 => exact kw_ok (C:=10012) (by norm_num) hPG hG (by positivity) G₀ (by norm_num) (by simp only [Par.Om];ring)
  | 3 => exact kw_ok h.c₃ hPA hH (by positivity) H₀ (by positivity) (by simp only [Par.Om];ring)
  | 4 =>
    change _ ≤ ((kx2 _ _ _ _ _:ℕ):ℝ)
    unfold kx2
    refine succ_shr ?_
    rw [Nat.mul_eq,Nat.add_eq,Nat.mul_eq,Nat.mul_eq,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    have h₁ := mul_le_mul hPA h.c₄ (by positivity) (Nat.cast_nonneg _)
    have h₂ := mul_le_mul hPG h.d₄ (by positivity) (Nat.cast_nonneg _)
    refine le_trans (le_of_eq ?_) (mul_le_mul (add_le_add h₁ h₂) hH (by positivity) (by positivity))
    simp only [Par.Om]
    ring
  | q+5 => exact kw_ok h.c₅ hPG hH (by positivity) H₀ (by positivity) (by change g*(2*1.0008*(Pw y n*(p.G y n*p.H y n))*p.l)*2^40*2^104 = _;ring)

/-- The pass gives packed weights. -/
theorem go_ok {o : Co} {p : Par} {y z N : ℝ} (hy : 4.2 ≤ y) (h : o.Ok p y z N) (hp : p.Ok) {k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} :
    ∀ (j : ℕ) {n : ℤ} {P R e r a b : ℕ} (W : ℕ → ℕ) (S : ℕ), St p y n P R e r a b → (n:ℝ) = N-1-z-j → o.go k j P R e r a b W S = true →
    ∃ w : ℕ → ℕ → ℕ, (∀ q i, i ≤ j → (if i = j then 31 else 1)*p.Om y (n+i) q*2^40 ≤ w q i) ∧
      ∃ F : ℕ → ℕ, (∀ q, F q = W q*B96^(j+1)+∑ i ∈ range (j+1), w q i*B96^(j-i)) ∧
      k (F 0) (F 1) (F 2) (F 3) (F 4) (F 5) (S+∑ q ∈ range 6, ∑ i ∈ range (j+1), w q i) = true
  | 0,n,P,R,e,r,a,b,W,S,s,hj,H => by
    rw [Co.go_zero,six_eq] at H
    refine ⟨fun q _ => o.w 0 (31*P) e r a b q,fun q i hi => ?_,fun q => pk (W q) (o.w 0 (31*P) e r a b q),fun q => ?_,?_⟩
    · obtain rfl : i = 0 := Nat.le_zero.mp hi
      rw [if_pos rfl,Nat.cast_zero,add_zero]
      exact weights_ok hy h hp s hj (by norm_num) (by push_cast;ring) q
    · simp [pk_eq]
    simpa only [sum_range_one] using! H
  | j+1,n,P,R,e,r,a,b,W,S,s,hj,H => by
    rw [Co.go_succ,six_eq] at H
    obtain ⟨w,hw,F,hF,hk⟩ := go_ok hy h hp j _ _ (s.next hp hy h) (by push_cast at hj ⊢;linarith only [hj]) H
    refine ⟨fun q i => Nat.casesOn i (o.w (j+1) P e r a b q) (fun i => w q i),fun q i hi => ?_,F,fun q => ?_,?_⟩
    · cases i with
      | zero =>
        rw [if_neg (by omega),Nat.cast_zero,add_zero]
        exact weights_ok hy h hp s hj zero_le_one (one_mul _) q
      | succ i =>
        have := hw q i (by omega)
        have e : n+1+(i:ℤ) = n+((i+1:ℕ):ℤ) := by push_cast;ring
        rw [e] at this
        simp only [Nat.succ_eq_add_one,Nat.add_right_cancel_iff] at this ⊢
        exact this
    · rw [hF q,pk_eq,sum_range_succ' _ (j+1)]
      simp only [Nat.sub_zero,Nat.add_sub_add_right]
      change _ = _+(_+o.w (j+1) P e r a b q*_)
      ring
    have e : ∑ q ∈ range 6, ∑ i ∈ range (j+1+1), (Nat.casesOn i (o.w (j+1) P e r a b q) (fun i => w q i):ℕ) =
        ∑ q ∈ range 6, o.w (j+1) P e r a b q+∑ q ∈ range 6, ∑ i ∈ range (j+1), w q i := by
      rw [←sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      rw [sum_range_succ' _ (j+1)]
      exact add_comm _ _
    rw [e,←add_assoc]
    exact hk

end Wits.Gaussian.V14.R17
end
