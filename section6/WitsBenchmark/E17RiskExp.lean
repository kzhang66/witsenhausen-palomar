/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17RiskTail

@[expose] public section

/-! E.17, risk tables, step 4: certified natural-number bounds of `exp (p/q)` (forty squarings), a strict
`force` for kernel evaluation, and packed table lookup. -/
open Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option exponentiation.threshold 2000

@[reducible] def force {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun n _ => f (Nat.succ n)) x
theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl

/-- One step of a strict test: peel the value. -/
theorem peel {x : ℕ} {f : ℕ → Bool} (h : force x f = true) : f x = true := by rwa [force_eq] at h

def also (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
theorem also_true {a b : Bool} (h : also a b = true) : a = true ∧ b = true := by
  cases a <;> simp_all [also]
theorem le_of_ble {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

def S100 : ℕ := 1267650600228229401496703205376
def V160 : ℕ := 1461501637330902918203684832716283019655932542976
def V260 : ℕ := 1852673427797059126777135760139006525652319754650249024631321344126610074238976
theorem S100_eq : (S100:ℝ) = 2^100 := by unfold S100;norm_num
theorem V160_eq : (V160:ℝ) = 2^160 := by unfold V160;norm_num
theorem V260_eq : (V260:ℝ) = 2^260 := by unfold V260;norm_num

def sqHi (n x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
  (fun _ f x => force (Nat.succ (Nat.shiftRight (Nat.mul x x) 100)) f) n x
def sqLo (n x : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
  (fun _ f x => force (Nat.shiftRight (Nat.mul x x) 100) f) n x

theorem shr_lo (x k : ℕ) : ((Nat.shiftRight x k:ℕ):ℝ) ≤ (x:ℝ)/2^k := by
  rw [show Nat.shiftRight x k = x/2^k from Nat.shiftRight_eq_div_pow x k]
  have : ((x/2^k:ℕ):ℝ) ≤ (x:ℝ)/((2^k:ℕ):ℝ) := Nat.cast_div_le
  rwa [Nat.cast_pow,Nat.cast_ofNat] at this
theorem div_lo (x q : ℕ) : ((Nat.div x q:ℕ):ℝ) ≤ (x:ℝ)/q := Nat.cast_div_le
theorem div_hi (x : ℕ) {q : ℕ} (hq : 0 < q) : (x:ℝ)/q ≤ (Nat.div x q:ℕ)+1 := by
  have h : x < x/q*q+q := Nat.lt_div_mul_add hq
  have h₂ : (x:ℝ) ≤ ((x/q*q+q:ℕ):ℝ) := by exact_mod_cast h.le
  rw [div_le_iff₀ (Nat.cast_pos.mpr hq)]
  push_cast at h₂
  change (x:ℝ) ≤ (((x/q:ℕ):ℝ)+1)*q
  linarith only [h₂]
theorem shr_hi (x k : ℕ) : (x:ℝ)/2^k ≤ (Nat.shiftRight x k:ℕ)+1 := by
  rw [show Nat.shiftRight x k = Nat.div x (2^k) from Nat.shiftRight_eq_div_pow x k]
  have := div_hi x (q:=2^k) (by positivity)
  rwa [Nat.cast_pow,Nat.cast_ofNat] at this
theorem shl_eq (x k : ℕ) : ((Nat.shiftLeft x k:ℕ):ℝ) = x*2^k := by
  rw [show Nat.shiftLeft x k = x*2^k from Nat.shiftLeft_eq x k,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem sqHi_succ (n x : ℕ) : sqHi (n+1) x = sqHi n (Nat.succ (Nat.shiftRight (Nat.mul x x) 100)) :=
  force_eq (Nat.succ (Nat.shiftRight (Nat.mul x x) 100)) (sqHi n)
theorem sqLo_succ (n x : ℕ) : sqLo (n+1) x = sqLo n (Nat.shiftRight (Nat.mul x x) 100) :=
  force_eq (Nat.shiftRight (Nat.mul x x) 100) (sqLo n)

theorem sqHi_ok : ∀ (n x : ℕ) (t : ℝ), Real.exp t*2^100 ≤ x → Real.exp (2^n*t)*2^100 ≤ sqHi n x
  | 0,x,t,h => by rw [pow_zero,one_mul];exact h
  | n+1,x,t,h => by
    rw [sqHi_succ,pow_succ,mul_assoc]
    refine sqHi_ok n _ (2*t) ?_
    have h₁ := shr_hi (Nat.mul x x) 100
    have h₂ : ((Nat.mul x x:ℕ):ℝ) = x*x := Nat.cast_mul x x
    have h₃ := mul_le_mul h h (by positivity) (Nat.cast_nonneg x)
    rw [h₂,div_le_iff₀ (by positivity)] at h₁
    rw [Nat.cast_succ,two_mul,Real.exp_add]
    have p : (0:ℝ) < 2^100 := by positivity
    refine le_of_mul_le_mul_right ?_ p
    linarith only [h₁,h₃]

theorem sqLo_ok : ∀ (n x : ℕ) (t : ℝ), (x:ℝ) ≤ Real.exp t*2^100 → (sqLo n x:ℝ) ≤ Real.exp (2^n*t)*2^100
  | 0,x,t,h => by rw [pow_zero,one_mul];exact h
  | n+1,x,t,h => by
    rw [sqLo_succ,pow_succ,mul_assoc]
    refine sqLo_ok n _ (2*t) ?_
    have h₁ := shr_lo (Nat.mul x x) 100
    have h₂ : ((Nat.mul x x:ℕ):ℝ) = x*x := Nat.cast_mul x x
    have h₃ := mul_le_mul h h (Nat.cast_nonneg x) (by positivity)
    rw [h₂,le_div_iff₀ (by positivity)] at h₁
    rw [two_mul,Real.exp_add]
    have p : (0:ℝ) < 2^100 := by positivity
    refine le_of_mul_le_mul_right ?_ p
    linarith only [h₁,h₃]

/-- `exp (p/q)` in units of `2^-100`, for `p/q ≤ 2^40`. -/
def xHi (p q : ℕ) : ℕ := force (Nat.succ (Nat.div (Nat.shiftLeft p 60) q)) fun t =>
  sqHi 40 (Nat.succ (Nat.add S100 (Nat.add t (Nat.shiftRight (Nat.mul t t) 100))))
def xLo (p q : ℕ) : ℕ := sqLo 40 (Nat.add S100 (Nat.div (Nat.shiftLeft p 60) q))

theorem exp_quad {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : Real.exp x ≤ 1+x+x^2 := by
  have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨by linarith only [h₀],h₁⟩))).2
  linarith only [this]

theorem split40 (z : ℝ) : z = 2^40*(z/2^40) := by field_simp

theorem xHi_ok {p q : ℕ} (hq : 0 < q) (hp : p ≤ 1000*q) : Real.exp ((p:ℝ)/q)*2^100 ≤ xHi p q := by
  unfold xHi
  rw [force_eq,split40 ((p:ℝ)/q)]
  apply sqHi_ok
  have q₀ : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have x₀ : 0 ≤ (p:ℝ)/q/2^40 := by positivity
  have x₁ : (p:ℝ)/q/2^40 ≤ 1 := by
    rw [div_le_iff₀ (by positivity),div_le_iff₀ q₀]
    have : (p:ℝ) ≤ 1000*q := by exact_mod_cast hp
    linarith only [this,q₀]
  have h₁ := div_hi (Nat.shiftLeft p 60) hq
  rw [shl_eq] at h₁
  have h₄ : (p:ℝ)*2^60/q = (p:ℝ)/q/2^40*2^100 := by field_simp
  rw [h₄,←Nat.cast_succ] at h₁
  generalize Nat.succ (Nat.div (Nat.shiftLeft p 60) q) = t at h₁ ⊢
  generalize (p:ℝ)/q/2^40 = x at x₀ x₁ h₁ ⊢
  have h₅ := shr_hi (Nat.mul t t) 100
  have h₂ : ((Nat.mul t t:ℕ):ℝ) = t*t := Nat.cast_mul t t
  rw [h₂,div_le_iff₀ (by positivity)] at h₅
  generalize Nat.shiftRight (Nat.mul t t) 100 = u at h₅ ⊢
  have h₆ := exp_quad x₀ x₁
  have h₇ := mul_le_mul h₁ h₁ (by positivity) (Nat.cast_nonneg t)
  have e₁ : ((Nat.succ (Nat.add S100 (Nat.add t u)):ℕ):ℝ) = 2^100+(t+u)+1 := by
    rw [Nat.cast_succ,show Nat.add S100 (Nat.add t u)=S100+(t+u) from rfl,Nat.cast_add,Nat.cast_add,S100_eq]
  rw [e₁]
  have p : (0:ℝ) < 2^100 := by positivity
  have h₈ : x^2*2^100 ≤ u+1 := by
    refine le_of_mul_le_mul_right ?_ p
    linarith only [h₅,h₇]
  linarith only [mul_le_mul_of_nonneg_right h₆ p.le,h₁,h₈]

theorem xLo_ok {p q : ℕ} : (xLo p q:ℝ) ≤ Real.exp ((p:ℝ)/q)*2^100 := by
  unfold xLo
  rw [split40 ((p:ℝ)/q)]
  apply sqLo_ok
  have h₁ := div_lo (Nat.shiftLeft p 60) q
  rw [shl_eq] at h₁
  have h₄ : (p:ℝ)*2^60/q = (p:ℝ)/q/2^40*2^100 := by ring
  rw [h₄] at h₁
  have h₂ := Real.add_one_le_exp ((p:ℝ)/q/2^40)
  have p' : (0:ℝ) < 2^100 := by positivity
  rw [show Nat.add S100 (Nat.div (Nat.shiftLeft p 60) q)=S100+(Nat.div (Nat.shiftLeft p 60) q) from rfl,
    Nat.cast_add,S100_eq]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ p'.le]

theorem S_le_sq : ∀ (n x : ℕ), S100 ≤ x → S100 ≤ sqLo n x
  | 0,_,h => h
  | n+1,x,h => by
    rw [sqLo_succ]
    apply S_le_sq
    rw [show Nat.shiftRight (Nat.mul x x) 100 = (x*x)/2^100 from Nat.shiftRight_eq_div_pow _ _,
      Nat.le_div_iff_mul_le (by positivity)]
    have e : (2:ℕ)^100 = S100 := by unfold S100;norm_num
    rw [e]
    exact Nat.mul_le_mul h h

theorem xLo_pos (p q : ℕ) : S100 ≤ xLo p q := S_le_sq _ _ (Nat.le_add_right _ _)

/-- `exp ((a-b)/q)` in units of `2^-160`. -/
def exHi (a b q : ℕ) : ℕ := cond (Nat.ble b a) (Nat.shiftLeft (xHi (Nat.sub a b) q) 60)
  (Nat.succ (Nat.div V260 (xLo (Nat.sub b a) q)))
def exLo (a b q : ℕ) : ℕ := cond (Nat.ble b a) (Nat.shiftLeft (xLo (Nat.sub a b) q) 60)
  (Nat.div V260 (xHi (Nat.sub b a) q))

theorem recip_exp {a b q : ℕ} (h : a ≤ b) :
    Real.exp (((a:ℝ)-b)/q) = (Real.exp (((b-a:ℕ):ℝ)/q))⁻¹ := by
  rw [←Real.exp_neg,Nat.cast_sub h];ring_nf

theorem recip_hi {X : ℕ} {E : ℝ} (hX : 0 < X) (h₅ : 0 < E) (h₁ : (X:ℝ) ≤ E*2^100) :
    E⁻¹*2^160 ≤ (Nat.succ (Nat.div V260 X):ℕ) := by
  have h₃ := div_hi V260 hX
  have h₂' : (0:ℝ) < X := Nat.cast_pos.mpr hX
  rw [Nat.cast_succ]
  refine le_trans ?_ h₃
  rw [V260_eq,le_div_iff₀ h₂']
  calc _ ≤ E⁻¹*2^160*(E*2^100) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = 2^260 := by field_simp
theorem S_pos : 0 < S100 := by unfold S100;norm_num

theorem cond_false {α : Type} {b : Bool} (h : b = false) (x y : α) : cond b x y = y := by rw [h];rfl
theorem cond_tru {α : Type} {b : Bool} (h : b = true) (x y : α) : cond b x y = x := by rw [h];rfl
theorem not_ble {a b : ℕ} (h : Nat.ble b a = false) : a ≤ b := by
  by_contra h₁
  rw [Nat.ble_eq_true_of_le (not_le.mp h₁).le] at h
  exact absurd h (by decide)

theorem exHi_ok {a b q : ℕ} (hq : 0 < q) (hp : a ≤ 1000*q+b) :
    Real.exp (((a:ℝ)-b)/q)*2^160 ≤ exHi a b q := by
  unfold exHi
  rcases h : Nat.ble b a with _|_
  · have h' : a ≤ b := not_ble h
    rw [cond_false rfl,recip_exp h']
    exact recip_hi (lt_of_lt_of_le S_pos (xLo_pos _ _)) (Real.exp_pos _) xLo_ok
  have h' : b ≤ a := Nat.le_of_ble_eq_true h
  rw [cond_tru rfl]
  have h₁ := xHi_ok (p:=Nat.sub a b) hq (Nat.sub_le_iff_le_add.mpr hp)
  rw [shl_eq]
  have e : ((Nat.sub a b:ℕ):ℝ) = a-b := Nat.cast_sub h'
  rw [e] at h₁
  linarith only [h₁]

theorem exLo_ok {a b q : ℕ} (hq : 0 < q) (hp : b ≤ 1000*q+a) :
    (exLo a b q:ℝ) ≤ Real.exp (((a:ℝ)-b)/q)*2^160 := by
  unfold exLo
  rcases h : Nat.ble b a with _|_
  · have h' : a ≤ b := by
      by_contra h₁
      rw [Nat.ble_eq_true_of_le (not_le.mp h₁).le] at h
      exact absurd h (by decide)
    change ((Nat.div V260 (xHi (Nat.sub b a) q):ℕ):ℝ) ≤ _
    have h₁ := xHi_ok (p:=Nat.sub b a) hq (Nat.sub_le_iff_le_add.mpr hp)
    change Real.exp (((b-a:ℕ):ℝ)/q)*2^100 ≤ _ at h₁
    have h₅ := Real.exp_pos (((b-a:ℕ):ℝ)/q)
    have h₂ : (0:ℝ) < xHi (Nat.sub b a) q := lt_of_lt_of_le (by positivity) h₁
    refine (div_lo _ _).trans ?_
    rw [recip_exp h',V260_eq,div_le_iff₀ h₂]
    generalize Real.exp (((b-a:ℕ):ℝ)/q) = E at h₁ h₅ ⊢
    calc (2:ℝ)^260 = E⁻¹*2^160*(E*2^100) := by field_simp;try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have h' : b ≤ a := Nat.le_of_ble_eq_true h
  change ((Nat.shiftLeft (xLo (Nat.sub a b) q) 60:ℕ):ℝ) ≤ _
  have h₁ : (xLo (Nat.sub a b) q:ℝ) ≤ _ := xLo_ok
  have e : ((Nat.sub a b:ℕ):ℝ) = a-b := Nat.cast_sub h'
  rw [e] at h₁
  rw [shl_eq]
  linarith only [h₁]

/-- `f n` for all `n < N`. -/
def allB (N : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun n b => cond (f n) b false) N
theorem allB_ok {f : ℕ → Bool} : ∀ {N : ℕ}, allB N f = true → ∀ n < N, f n = true
  | 0,_,n,hn => absurd hn (Nat.not_lt_zero _)
  | N+1,h,n,hn => by
    have h' : cond (f N) (allB N f) false = true := h
    rcases hf : f N with _|_
    · rw [hf] at h';exact absurd h' (by simp)
    rw [hf] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h₁|rfl
    · exact allB_ok h' n h₁
    exact hf

/-- Packed table. -/
def look (T w m n : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul w n)) m

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
end
