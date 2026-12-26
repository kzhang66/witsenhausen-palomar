/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.R17Wave
public import WitsBenchmark.E17RiskExp

@[expose] public section

/-! E.17, risk tables by an analytic mesh, step 3: the monomials `σ^i (1-σ)^j` of the logistic
function, and tables whose chords bound them from above or from below. -/
open Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.R17
open Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option maxRecDepth 4000
set_option exponentiation.threshold 2000
variable {f f' f'' : ℝ → ℝ} {a h C u t s p q : ℝ} {i j : ℕ}

/-! ### Chords -/
theorem chord_up (h₀ : 0 ≤ h) (d₁ : ∀ x, HasDerivAt f (f' x) x) (d₂ : ∀ x, HasDerivAt f' (f'' x) x)
    (hC : ∀ x ∈ Icc a (a+h), -C ≤ f'' x) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) :
    f (a+u*h) ≤ (1-u)*f a+u*f (a+h)+C*(u*(1-u))*h^2/2 := by
  let g := fun x : ℝ => f x+C*x^2/2
  have fd (x : ℝ) : HasDerivAt g (f' x+C*x) x := by
    have h₂ := (d₁ x).fun_add (((hasDerivAt_pow 2 x).const_mul C).div_const 2)
    refine HasDerivAt.congr_deriv h₂ ?_
    push_cast
    ring
  have gd (x : ℝ) : HasDerivAt (fun x => f' x+C*x) (f'' x+C) x := by
    have h₂ := (d₂ x).fun_add ((hasDerivAt_id' x).const_mul C)
    refine HasDerivAt.congr_deriv h₂ ?_
    ring
  have hc : ConvexOn ℝ (Icc a (a+h)) g := by
    apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
      (fun x _ => (fd x).continuousAt.continuousWithinAt)
      (fun x _ => (fd x).differentiableAt.differentiableWithinAt)
    have e : deriv g = fun x => f' x+C*x := funext fun x => (fd x).deriv
    rw [e]
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _).interior
      (fun x _ => (gd x).continuousAt.continuousWithinAt)
      (fun x _ => (gd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(gd x).deriv]
    linarith only [hC x (interior_subset (interior_subset hx))]
  have k := hc.2 (left_mem_Icc.mpr (by linarith only [h₀])) (right_mem_Icc.mpr (by linarith only [h₀]))
    (sub_nonneg.mpr u₁) u₀ (by ring)
  simp only [smul_eq_mul,g] at k
  rw [show (1-u)*a+u*(a+h) = a+u*h by ring] at k
  linarith only [k]

theorem chord_dn (h₀ : 0 ≤ h) (d₁ : ∀ x, HasDerivAt f (f' x) x) (d₂ : ∀ x, HasDerivAt f' (f'' x) x)
    (hC : ∀ x ∈ Icc a (a+h), f'' x ≤ C) (u₀ : 0 ≤ u) (u₁ : u ≤ 1) :
    (1-u)*f a+u*f (a+h)-C*(u*(1-u))*h^2/2 ≤ f (a+u*h) := by
  have := chord_up (f:=fun x => -f x) (f':=fun x => -f' x) (f'':=fun x => -f'' x) (C:=C) h₀
    (fun x => (d₁ x).fun_neg) (fun x => (d₂ x).fun_neg) (fun x hx => neg_le_neg (hC x hx)) u₀ u₁
  linarith only [this]

theorem quarter (u : ℝ) : u*(1-u) ≤ 1/4 := by nlinarith only [sq_nonneg (u-1/2)]

/-! ### The monomials -/
def mono (i j : ℕ) (t : ℝ) : ℝ := sig t^i*(1-sig t)^j
def slope (i j : ℕ) (t : ℝ) : ℝ := i*(1-sig t)-j*sig t

theorem sig_co (t : ℝ) : 0 < 1-sig t := sub_pos.mpr (sig_lt t)
theorem mono_pos (i j : ℕ) (t : ℝ) : 0 < mono i j t := mul_pos (pow_pos (sig_pos t) _) (pow_pos (sig_co t) _)
theorem mono_neg (i j : ℕ) (t : ℝ) : mono i j (-t) = mono j i t := by unfold mono;rw [sig_neg];ring_nf

theorem sig_deriv (t : ℝ) : HasDerivAt sig (sig t*(1-sig t)) t := by
  have p : (1+Real.exp (-t)) ≠ 0 := by positivity
  have h := (((hasDerivAt_neg t).exp).const_add 1).fun_inv p
  refine HasDerivAt.congr_deriv h ?_
  unfold sig
  field_simp
  (try ring)
theorem sig_mono : Monotone sig := monotone_of_deriv_nonneg (fun t => (sig_deriv t).differentiableAt) fun t => by
  rw [(sig_deriv t).deriv];exact (mul_pos (sig_pos t) (sig_co t)).le

theorem mono_deriv (i j : ℕ) (t : ℝ) : HasDerivAt (mono i j) (mono i j t*slope i j t) t := by
  have h₁ := (sig_deriv t).fun_pow i
  have h₂ := ((sig_deriv t).const_sub 1).fun_pow j
  refine HasDerivAt.congr_deriv (h₁.fun_mul h₂) ?_
  unfold mono slope
  rcases i with _|i <;> rcases j with _|j <;> simp only [Nat.cast_zero,Nat.cast_succ,pow_zero,pow_succ,Nat.add_sub_cancel] <;> ring
theorem mono_deriv2 (i j : ℕ) (t : ℝ) : HasDerivAt (fun t => mono i j t*slope i j t)
    (mono i j t*(slope i j t^2-(i+j)*(sig t*(1-sig t)))) t := by
  have h := (sig_deriv t)
  have h₂ : HasDerivAt (slope i j) (-((i+j)*(sig t*(1-sig t)))) t := by
    refine HasDerivAt.congr_deriv (((h.const_sub 1).const_mul (i:ℝ)).fun_sub (h.const_mul (j:ℝ))) ?_
    ring
  refine HasDerivAt.congr_deriv ((mono_deriv i j t).fun_mul h₂) ?_
  ring

/-! ### Certified values -/
def S64 : ℕ := 18446744073709551616
def V164 : ℕ := 23384026197294446691258957323460528314494920687616
theorem S64_eq : (S64:ℝ) = 2^64 := by unfold S64;norm_num
theorem V164_eq : (V164:ℝ) = 2^164 := by unfold V164;norm_num

/-- `exp (-n/10)` in units of `2^-100`: one packed table, certified by forty squarings. -/
def atE (T n : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 104 n)) 20282409603651670423947251286015
def tryE (T n : ℕ) : Bool := also (Nat.ble (exHi 0 n 10) (Nat.shiftLeft (atE T n) 60))
  (Nat.ble (Nat.shiftLeft (atE T n) 60) (Nat.add (exLo 0 n 10) 1208925819614629174706176))
def EOK (T : ℕ) : Prop := ∀ n : ℕ, n < 1002 → Real.exp (-((n:ℝ)/10))*2^100 ≤ atE T n ∧ (atE T n:ℝ) ≤ Real.exp (-((n:ℝ)/10))*2^100+2^20

theorem tryE_ok {T n : ℕ} (hn : n ≤ 10000) (h : tryE T n = true) :
    Real.exp (-((n:ℝ)/10))*2^100 ≤ atE T n ∧ (atE T n:ℝ) ≤ Real.exp (-((n:ℝ)/10))*2^100+2^20 := by
  obtain ⟨h₁,h₂⟩ := also_true h
  have a₁ := exHi_ok (a:=0) (b:=n) (q:=10) (by norm_num) (by omega)
  have a₂ := exLo_ok (a:=0) (b:=n) (q:=10) (by norm_num) (by omega)
  have k₁ : ((exHi 0 n 10:ℕ):ℝ) ≤ ((atE T n).shiftLeft 60:ℕ) := by exact_mod_cast le_of_ble h₁
  have k₂ : (((atE T n).shiftLeft 60:ℕ):ℝ) ≤ ((exLo 0 n 10+1208925819614629174706176:ℕ):ℝ) := by exact_mod_cast le_of_ble h₂
  rw [shl_eq] at k₁ k₂
  push_cast at a₁ a₂ k₂
  rw [show ((0:ℝ)-n)/10 = -(n/10) by ring] at a₁ a₂
  have p : (0:ℝ) < 2^60 := by positivity
  constructor
  · refine le_of_mul_le_mul_right ?_ p
    linarith only [a₁,k₁]
  refine le_of_mul_le_mul_right ?_ p
  linarith only [a₂,k₂]

/-- `σ (n/10)` in units of `2^-64`. -/
def pHi (T n : ℕ) : ℕ := Nat.succ (Nat.div V164 (Nat.add S100 (Nat.sub (atE T n) 1048576)))
def pLo (T n : ℕ) : ℕ := Nat.div V164 (Nat.add S100 (atE T n))
theorem S100_pos (x : ℕ) : 0 < Nat.add S100 x := Nat.add_pos_left S_pos x

theorem pHi_ok {T n : ℕ} (hT : EOK T) (hn : n < 1002) : sig ((n:ℝ)/10)*2^64 ≤ pHi T n := by
  have h := (hT n hn).2
  have h₁ := div_hi V164 (S100_pos (Nat.sub (atE T n) 1048576))
  have h₂ : ((Nat.sub (atE T n) 1048576:ℕ):ℝ) ≤ Real.exp (-((n:ℝ)/10))*2^100 := by
    rcases le_total (atE T n) 1048576 with k|k
    · rw [show Nat.sub (atE T n) 1048576 = 0 from Nat.sub_eq_zero_of_le k,Nat.cast_zero];positivity
    rw [show Nat.sub (atE T n) 1048576 = atE T n-1048576 from rfl,Nat.cast_sub k]
    push_cast
    linarith only [h]
  unfold pHi
  generalize Nat.sub (atE T n) 1048576 = w at h₁ h₂ ⊢
  rw [Nat.cast_succ]
  refine le_trans ?_ h₁
  rw [V164_eq,Nat.add_eq,Nat.cast_add,S100_eq]
  unfold sig
  have p := Real.exp_pos (-((n:ℝ)/10))
  rw [inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h₂]
theorem pLo_ok {T n : ℕ} (hT : EOK T) (hn : n < 1002) : (pLo T n:ℝ) ≤ sig ((n:ℝ)/10)*2^64 := by
  have h := (hT n hn).1
  unfold pLo
  refine (div_lo _ _).trans ?_
  rw [V164_eq,Nat.add_eq,Nat.cast_add,S100_eq]
  unfold sig
  have p := Real.exp_pos (-((n:ℝ)/10))
  rw [inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h]

/-! ### One cell of a table -/
/-- Enclosure of the logistic function on a cell: `P₀ ≤ σ ≤ P₁`, `Q₁ ≤ 1-σ ≤ Q₀`, in units of `2^-64`. -/
structure Enc (P₀ P₁ Q₀ Q₁ : ℕ) (a b : ℝ) : Prop where
  p₀ : ∀ t ∈ Icc a b, (P₀:ℝ) ≤ sig t*2^64
  p₁ : ∀ t ∈ Icc a b, sig t*2^64 ≤ P₁
  q₀ : ∀ t ∈ Icc a b, (1-sig t)*2^64 ≤ Q₀
  q₁ : ∀ t ∈ Icc a b, (Q₁:ℝ) ≤ (1-sig t)*2^64
theorem Enc.swap {P₀ P₁ Q₀ Q₁ : ℕ} {a b : ℝ} (h : Enc P₀ P₁ Q₀ Q₁ a b) : Enc Q₁ Q₀ P₁ P₀ (-b) (-a) := by
  have k (t : ℝ) (ht : t ∈ Icc (-b) (-a)) : -t ∈ Icc a b := ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  constructor <;> intro t ht <;> [have := h.q₁ _ (k t ht);have := h.q₀ _ (k t ht);have := h.p₁ _ (k t ht);have := h.p₀ _ (k t ht)] <;>
    rw [sig_neg] at this <;> linarith only [this]

/-- Upper bound of the monomial, scale `2^(64(i+j))`. -/
def pw (i j P Q : ℕ) : ℕ := Nat.mul (Nat.pow P i) (Nat.pow Q j)
theorem pw_cast (i j P Q : ℕ) : (pw i j P Q:ℝ) = (P:ℝ)^i*(Q:ℝ)^j := by
  rw [pw,show Nat.mul (Nat.pow P i) (Nat.pow Q j) = P^i*Q^j from rfl];push_cast;rfl
theorem pw_hi {P Q : ℕ} (hp : sig t*2^64 ≤ P) (hq : (1-sig t)*2^64 ≤ Q) : mono i j t*(2^64)^(i+j) ≤ pw i j P Q := by
  rw [pw_cast,mono,pow_add]
  have h₁ := pow_le_pow_left₀ (mul_nonneg (sig_pos t).le (by positivity)) hp i
  have h₂ := pow_le_pow_left₀ (mul_nonneg (sig_co t).le (by positivity)) hq j
  calc _ = (sig t*2^64)^i*((1-sig t)*2^64)^j := by rw [mul_pow,mul_pow];ring
    _ ≤ _ := mul_le_mul h₁ h₂ (pow_nonneg (mul_nonneg (sig_co t).le (by positivity)) _) (by positivity)
theorem pw_lo {P Q : ℕ} (hp : (P:ℝ) ≤ sig t*2^64) (hq : (Q:ℝ) ≤ (1-sig t)*2^64) : (pw i j P Q:ℝ) ≤ mono i j t*(2^64)^(i+j) := by
  rw [pw_cast,mono,pow_add]
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg P) hp i
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg Q) hq j
  calc _ ≤ (sig t*2^64)^i*((1-sig t)*2^64)^j := mul_le_mul h₁ h₂ (by positivity) (pow_nonneg (mul_nonneg (sig_pos t).le (by positivity)) _)
    _ = _ := by rw [mul_pow,mul_pow];ring

/-- Lower bound of `|slope|`, upper bound of `|slope|`. -/
def sLo (i j P₀ P₁ Q₀ Q₁ : ℕ) : ℕ := Nat.add (Nat.sub (Nat.mul i Q₁) (Nat.mul j P₁)) (Nat.sub (Nat.mul j P₀) (Nat.mul i Q₀))
def sHi (i j P₀ P₁ Q₀ Q₁ : ℕ) : ℕ := Nat.add (Nat.sub (Nat.mul i Q₀) (Nat.mul j P₀)) (Nat.sub (Nat.mul j P₁) (Nat.mul i Q₁))

theorem sLo_ok {P₀ P₁ Q₀ Q₁ : ℕ} {a b : ℝ} (h : Enc P₀ P₁ Q₀ Q₁ a b) (ht : t ∈ Icc a b) :
    (sLo i j P₀ P₁ Q₀ Q₁:ℝ) ≤ |slope i j t| *2^64 := by
  have h₁ := h.p₀ t ht
  have h₂ := h.p₁ t ht
  have h₃ := h.q₀ t ht
  have h₄ := h.q₁ t ht
  have i₀ : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have j₀ : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have p : (0:ℝ) < 2^64 := by positivity
  have e : slope i j t*2^64 = i*((1-sig t)*2^64)-j*(sig t*2^64) := by unfold slope;ring
  change ((i*Q₁-j*P₁+(j*P₀-i*Q₀):ℕ):ℝ) ≤ _
  have m₁ := mul_le_mul_of_nonneg_left h₁ j₀
  have m₂ := mul_le_mul_of_nonneg_left h₂ j₀
  have m₃ := mul_le_mul_of_nonneg_left h₃ i₀
  have m₄ := mul_le_mul_of_nonneg_left h₄ i₀
  rcases le_total (i*Q₁) (j*P₁) with k₁|k₁ <;> rcases le_total (j*P₀) (i*Q₀) with k₂|k₂
  · rw [Nat.sub_eq_zero_of_le k₁,Nat.sub_eq_zero_of_le k₂];push_cast;positivity
  · rw [Nat.sub_eq_zero_of_le k₁,zero_add,Nat.cast_sub k₂]
    push_cast
    have := mul_le_mul_of_nonneg_right (neg_le_abs (slope i j t)) p.le
    linarith only [this,e,m₁,m₃]
  · rw [Nat.sub_eq_zero_of_le k₂,add_zero,Nat.cast_sub k₁]
    push_cast
    have := mul_le_mul_of_nonneg_right (le_abs_self (slope i j t)) p.le
    linarith only [this,e,m₂,m₄]
  have c₁ : (j*P₁:ℝ) ≤ i*Q₁ := by exact_mod_cast k₁
  have c₂ : (i*Q₀:ℝ) ≤ j*P₀ := by exact_mod_cast k₂
  rw [Nat.cast_add,Nat.cast_sub k₁,Nat.cast_sub k₂]
  push_cast
  have := mul_nonneg (abs_nonneg (slope i j t)) p.le
  linarith only [this,m₁,m₂,m₃,m₄,c₁,c₂]
theorem sHi_ok {P₀ P₁ Q₀ Q₁ : ℕ} {a b : ℝ} (h : Enc P₀ P₁ Q₀ Q₁ a b) (ht : t ∈ Icc a b) :
    |slope i j t| *2^64 ≤ sHi i j P₀ P₁ Q₀ Q₁ := by
  have h₁ := h.p₀ t ht
  have h₂ := h.p₁ t ht
  have h₃ := h.q₀ t ht
  have h₄ := h.q₁ t ht
  have i₀ : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have j₀ : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have p : (0:ℝ) < 2^64 := by positivity
  have e : slope i j t*2^64 = i*((1-sig t)*2^64)-j*(sig t*2^64) := by unfold slope;ring
  change _ ≤ ((i*Q₀-j*P₀+(j*P₁-i*Q₁):ℕ):ℝ)
  have m₁ := mul_le_mul_of_nonneg_left h₁ j₀
  have m₂ := mul_le_mul_of_nonneg_left h₂ j₀
  have m₃ := mul_le_mul_of_nonneg_left h₃ i₀
  have m₄ := mul_le_mul_of_nonneg_left h₄ i₀
  have s (A B : ℕ) : (A:ℝ)-B ≤ (A-B:ℕ) := by
    rcases le_total A B with k|k
    · rw [Nat.sub_eq_zero_of_le k];have : (A:ℝ) ≤ B := by exact_mod_cast k
      push_cast;linarith only [this]
    rw [Nat.cast_sub k]
  have s₁ := s (i*Q₀) (j*P₀)
  have s₂ := s (j*P₁) (i*Q₁)
  have z₁ : (0:ℝ) ≤ (i*Q₀-j*P₀:ℕ) := Nat.cast_nonneg _
  have z₂ : (0:ℝ) ≤ (j*P₁-i*Q₁:ℕ) := Nat.cast_nonneg _
  push_cast at s₁ s₂ ⊢
  rcases abs_cases (slope i j t) with ⟨k,_⟩|⟨k,_⟩ <;> rw [k]
  · linarith only [e,s₁,z₂,m₁,m₃]
  linarith only [e,s₂,z₁,m₂,m₄]

/-- Bounds of minus and plus the second derivative, scale `2^(64(i+j+2))`. -/
def cUp (i j P₀ P₁ Q₀ Q₁ : ℕ) : ℕ := Nat.mul (pw i j P₁ Q₀)
  (Nat.sub (Nat.mul (Nat.add i j) (Nat.mul P₁ Q₀)) (Nat.pow (sLo i j P₀ P₁ Q₀ Q₁) 2))
def cDn (i j P₀ P₁ Q₀ Q₁ : ℕ) : ℕ := Nat.mul (pw i j P₁ Q₀)
  (Nat.sub (Nat.pow (sHi i j P₀ P₁ Q₀ Q₁) 2) (Nat.mul (Nat.add i j) (Nat.mul P₀ Q₁)))

theorem sub_real (A B : ℕ) : (A:ℝ)-B ≤ (Nat.sub A B:ℕ) := by
  change (A:ℝ)-B ≤ (A-B:ℕ)
  rcases le_total A B with k|k
  · rw [Nat.sub_eq_zero_of_le k];have : (A:ℝ) ≤ B := by exact_mod_cast k
    push_cast;linarith only [this]
  rw [Nat.cast_sub k]

theorem cUp_ok {P₀ P₁ Q₀ Q₁ : ℕ} {a b : ℝ} (h : Enc P₀ P₁ Q₀ Q₁ a b) (ht : t ∈ Icc a b) :
    -(cUp i j P₀ P₁ Q₀ Q₁:ℝ)/(2^64)^(i+j+2) ≤ mono i j t*(slope i j t^2-(i+j)*(sig t*(1-sig t))) := by
  have m := pw_hi (i:=i) (j:=j) (h.p₁ t ht) (h.q₀ t ht)
  have m₀ := (mono_pos i j t).le
  have k := sub_real (Nat.mul (Nat.add i j) (Nat.mul P₁ Q₀)) (Nat.pow (sLo i j P₀ P₁ Q₀ Q₁) 2)
  have z : (0:ℝ) ≤ (Nat.sub (Nat.mul (Nat.add i j) (Nat.mul P₁ Q₀)) (Nat.pow (sLo i j P₀ P₁ Q₀ Q₁) 2):ℕ) := Nat.cast_nonneg _
  have s := pow_le_pow_left₀ (Nat.cast_nonneg _) (sLo_ok (i:=i) (j:=j) h ht) 2
  have r := mul_le_mul (h.p₁ t ht) (h.q₀ t ht) (mul_nonneg (sig_co t).le (by positivity)) (Nat.cast_nonneg _)
  have ij : (0:ℝ) ≤ i+j := by positivity
  have r := mul_le_mul_of_nonneg_left r ij
  rw [mul_pow,sq_abs] at s
  rw [show ((Nat.mul (Nat.add i j) (Nat.mul P₁ Q₀):ℕ):ℝ) = (i+j)*(P₁*Q₀) by
      change (((i+j)*(P₁*Q₀):ℕ):ℝ) = _;push_cast;rfl,
    show ((Nat.pow (sLo i j P₀ P₁ Q₀ Q₁) 2:ℕ):ℝ) = (sLo i j P₀ P₁ Q₀ Q₁:ℝ)^2 by
      change ((sLo i j P₀ P₁ Q₀ Q₁^2:ℕ):ℝ) = _;push_cast;rfl] at k
  unfold cUp
  rw [Nat.mul_eq,Nat.cast_mul]
  generalize ((Nat.sub (Nat.mul (Nat.add i j) (Nat.mul P₁ Q₀)) (Nat.pow (sLo i j P₀ P₁ Q₀ Q₁) 2):ℕ):ℝ) = Z at k z ⊢
  have key : ((i+j)*(sig t*(1-sig t))-slope i j t^2)*(2^64)^2 ≤ Z := by linarith only [k,s,r]
  have a₁ := mul_le_mul_of_nonneg_left key (mul_nonneg m₀ (by positivity : (0:ℝ) ≤ (2^64)^(i+j)))
  have a₂ := mul_le_mul_of_nonneg_right m z
  rw [neg_div,neg_le,div_eq_mul_inv,←div_eq_mul_inv,le_div_iff₀ (by positivity),pow_add]
  linarith only [a₁,a₂]
theorem cDn_ok {P₀ P₁ Q₀ Q₁ : ℕ} {a b : ℝ} (h : Enc P₀ P₁ Q₀ Q₁ a b) (ht : t ∈ Icc a b) :
    mono i j t*(slope i j t^2-(i+j)*(sig t*(1-sig t))) ≤ (cDn i j P₀ P₁ Q₀ Q₁:ℝ)/(2^64)^(i+j+2) := by
  have m := pw_hi (i:=i) (j:=j) (h.p₁ t ht) (h.q₀ t ht)
  have m₀ := (mono_pos i j t).le
  have k := sub_real (Nat.pow (sHi i j P₀ P₁ Q₀ Q₁) 2) (Nat.mul (Nat.add i j) (Nat.mul P₀ Q₁))
  have z : (0:ℝ) ≤ (Nat.sub (Nat.pow (sHi i j P₀ P₁ Q₀ Q₁) 2) (Nat.mul (Nat.add i j) (Nat.mul P₀ Q₁)):ℕ) := Nat.cast_nonneg _
  have s := pow_le_pow_left₀ (by positivity) (sHi_ok (i:=i) (j:=j) h ht) 2
  have r := mul_le_mul (h.p₀ t ht) (h.q₁ t ht) (Nat.cast_nonneg _) (mul_nonneg (sig_pos t).le (by positivity))
  have ij : (0:ℝ) ≤ i+j := by positivity
  have r := mul_le_mul_of_nonneg_left r ij
  rw [mul_pow,sq_abs] at s
  rw [show ((Nat.mul (Nat.add i j) (Nat.mul P₀ Q₁):ℕ):ℝ) = (i+j)*(P₀*Q₁) by
      change (((i+j)*(P₀*Q₁):ℕ):ℝ) = _;push_cast;rfl,
    show ((Nat.pow (sHi i j P₀ P₁ Q₀ Q₁) 2:ℕ):ℝ) = (sHi i j P₀ P₁ Q₀ Q₁:ℝ)^2 by
      change ((sHi i j P₀ P₁ Q₀ Q₁^2:ℕ):ℝ) = _;push_cast;rfl] at k
  unfold cDn
  rw [Nat.mul_eq,Nat.cast_mul]
  generalize ((Nat.sub (Nat.pow (sHi i j P₀ P₁ Q₀ Q₁) 2) (Nat.mul (Nat.add i j) (Nat.mul P₀ Q₁)):ℕ):ℝ) = Z at k z ⊢
  have key : (slope i j t^2-(i+j)*(sig t*(1-sig t)))*(2^64)^2 ≤ Z := by linarith only [k,s,r]
  have a₁ := mul_le_mul_of_nonneg_left key (mul_nonneg m₀ (by positivity : (0:ℝ) ≤ (2^64)^(i+j)))
  have a₂ := mul_le_mul_of_nonneg_right m z
  rw [le_div_iff₀ (by positivity),pow_add]
  linarith only [a₁,a₂]

end Wits.Gaussian.V14.R17
end
