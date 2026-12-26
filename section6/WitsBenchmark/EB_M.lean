/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Imports

@[expose] public section

/-! ### EB -/
section
set_option maxHeartbeats 4000000
set_option autoImplicit false
/-! Endpoint matrix, part 1: signed fixed-point balls with raw natural-number arithmetic (unit 2^-40). -/
namespace Wits.Gaussian.V14.Red.EP
/-- bind a number: the kernel evaluates `n` once -/
def bnd {α : Type} (n : Nat) (k : Nat → α) : α := Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (Nat.succ m)) n
theorem bnd_eq {α : Type} (n : Nat) (k : Nat → α) : bnd n k = k n := by cases n <;> rfl
/-- the unit -/
def S : Nat := 1099511627776
theorem S_pos : (0:ℝ) < S := by norm_num [S]
structure B3 where
  p : Nat
  n : Nat
  r : Nat
/-- centre of the ball in units -/
def B3.c (b : B3) : ℝ := (b.p:ℝ)-b.n
def B3.Holds (b : B3) (x : ℝ) : Prop := |x*S-b.c| ≤ b.r
def shr (x : Nat) : Nat := Nat.shiftRight x 40
theorem shr_le (x : Nat) : ((shr x : Nat):ℝ)*S ≤ x ∧ (x:ℝ) ≤ ((shr x : Nat):ℝ)*S+S := by
  have h : shr x = x/S := by rw [shr, show Nat.shiftRight x 40 = x >>> 40 from rfl, Nat.shiftRight_eq_div_pow]; rfl
  rw [h]
  constructor
  · exact_mod_cast Nat.div_mul_le_self x S
  · exact_mod_cast (Nat.lt_div_mul_add (by norm_num [S] : 0 < S)).le
theorem div_le' (x q : Nat) (hq : 0 < q) : ((Nat.div x q : Nat):ℝ)*q ≤ x ∧ (x:ℝ) ≤ ((Nat.div x q : Nat):ℝ)*q+q := by
  show ((x/q : Nat):ℝ)*q ≤ x ∧ (x:ℝ) ≤ ((x/q : Nat):ℝ)*q+q
  constructor
  · exact_mod_cast Nat.div_mul_le_self x q
  · exact_mod_cast (Nat.lt_div_mul_add hq).le
def add3 (a b : B3) : B3 := ⟨Nat.add a.p b.p,Nat.add a.n b.n,Nat.add a.r b.r⟩
def neg3 (a : B3) : B3 := ⟨a.n,a.p,a.r⟩
def wid (a : B3) (t : Nat) : B3 := ⟨a.p,a.n,Nat.add a.r t⟩
def mul3 (a b : B3) : B3 :=
  ⟨shr (Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n)),shr (Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p)),
   Nat.add (shr (Nat.add (Nat.mul (Nat.add a.p a.n) b.r) (Nat.mul (Nat.add (Nat.add b.p b.n) b.r) a.r))) 3⟩
/-- quotient by a positive ball with `n = 0` -/
def div3 (a b : B3) : B3 :=
  ⟨Nat.div (Nat.mul a.p S) b.p,Nat.div (Nat.mul a.n S) b.p,
   Nat.add (Nat.div (Nat.add (Nat.mul a.r S) (Nat.mul (Nat.add (Nat.div (Nat.mul (Nat.add a.p a.n) S) b.p) 1) b.r)) (Nat.sub b.p b.r)) 3⟩
/-- multiply by the fraction k/d -/
def frac (a : B3) (k d : Nat) : B3 := ⟨Nat.div (Nat.mul a.p k) d,Nat.div (Nat.mul a.n k) d,Nat.add (Nat.div (Nat.mul a.r k) d) 3⟩
def one3 : B3 := ⟨S,0,0⟩
variable {a b : B3} {x y : ℝ}
theorem B3.Holds.add (ha : a.Holds x) (hb : b.Holds y) : (add3 a b).Holds (x+y) := by
  unfold B3.Holds B3.c at *
  simp only [add3,Nat.add_eq,Nat.cast_add]
  rw [show (x+y)*(S:ℝ)-((a.p:ℝ)+b.p-(a.n+b.n)) = (x*S-((a.p:ℝ)-a.n))+(y*S-((b.p:ℝ)-b.n)) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)
theorem B3.Holds.neg (ha : a.Holds x) : (neg3 a).Holds (-x) := by
  unfold B3.Holds B3.c at *
  simp only [neg3]
  rwa [show -x*(S:ℝ)-((a.n:ℝ)-a.p) = -(x*S-((a.p:ℝ)-a.n)) by ring,abs_neg]
theorem B3.Holds.wid {t : Nat} {x' : ℝ} (ha : a.Holds x) (h : |x'-x| *S ≤ t) : (wid a t).Holds x' := by
  unfold B3.Holds B3.c at *
  simp only [Wits.Gaussian.V14.Red.EP.wid,Nat.add_eq,Nat.cast_add]
  rw [show x'*(S:ℝ)-((a.p:ℝ)-a.n) = (x*S-((a.p:ℝ)-a.n))+(x'-x)*S by ring]
  refine (abs_add_le _ _).trans (add_le_add ha ?_)
  rwa [abs_mul,abs_of_pos S_pos]
theorem B3.Holds.one : one3.Holds 1 := by simp [B3.Holds,B3.c,one3]
theorem c_abs (a : B3) : |a.c| ≤ (a.p:ℝ)+a.n := by
  unfold B3.c
  have h₁ : (0:ℝ) ≤ a.p := Nat.cast_nonneg _
  have h₂ : (0:ℝ) ≤ a.n := Nat.cast_nonneg _
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem B3.Holds.size (ha : a.Holds x) : |x| *S ≤ (a.p:ℝ)+a.n+a.r := by
  rw [show |x| *(S:ℝ) = |x*S| by rw [abs_mul,abs_of_pos S_pos]]
  have h := abs_add_le (x*S-a.c) a.c
  rw [sub_add_cancel] at h
  have := c_abs a
  unfold B3.Holds at ha
  linarith
theorem B3.Holds.mul (ha : a.Holds x) (hb : b.Holds y) : (mul3 a b).Holds (x*y) := by
  have hy := hb.size
  have hx := c_abs a
  unfold B3.Holds at *
  have hS := S_pos
  have h₁ := shr_le (Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n))
  have h₂ := shr_le (Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p))
  have h₃ := shr_le (Nat.add (Nat.mul (Nat.add a.p a.n) b.r) (Nat.mul (Nat.add (Nat.add b.p b.n) b.r) a.r))
  simp only [mul3,B3.c]
  set P := shr (Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n))
  set N := shr (Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p))
  set R := shr (Nat.add (Nat.mul (Nat.add a.p a.n) b.r) (Nat.mul (Nat.add (Nat.add b.p b.n) b.r) a.r))
  simp only [Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h₁ h₂ h₃ ⊢
  have hr : |x*S*(y*S)-a.c*b.c| ≤ ((a.p:ℝ)+a.n)*b.r+((b.p:ℝ)+b.n+b.r)*a.r := by
    rw [show x*S*(y*S)-a.c*b.c = a.c*(y*S-b.c)+(x*S-a.c)*(y*S) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul hx hb (abs_nonneg _) (by positivity)
    · rw [abs_mul,abs_mul,abs_of_pos hS,mul_comm]; exact mul_le_mul hy ha (abs_nonneg _) (by positivity)
  have hc : a.c*b.c = ((a.p:ℝ)*b.p+a.n*b.n)-(a.p*b.n+a.n*b.p) := by unfold B3.c; ring
  rw [hc] at hr
  have h := abs_le.mp hr
  refine le_of_mul_le_mul_right ?_ hS
  rw [show ∀ t:ℝ, |t| *(S:ℝ) = |t*S| from fun t => by rw [abs_mul,abs_of_pos hS]]
  refine abs_le.mpr ⟨?_,?_⟩
  · nlinarith only [h.1,h.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,hS]
  · nlinarith only [h.1,h.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,hS]
theorem B3.Holds.div (ha : a.Holds x) (hb : b.Holds y) (h₀ : b.n = 0) (h : b.r < b.p) : (div3 a b).Holds (x/y) := by
  have hS := S_pos
  have hq : (0:ℝ) < b.p := by exact_mod_cast (Nat.zero_le _).trans_lt h
  have hbr : (b.r:ℝ) < b.p := by exact_mod_cast h
  have hcb : b.c = b.p := by simp [B3.c,h₀]
  have hx := c_abs a
  unfold B3.Holds at *
  rw [hcb] at hb
  have hy : (b.p:ℝ)-b.r ≤ y*S := by linarith [(abs_le.mp hb).1]
  have hyp : 0 < y*S := by linarith
  have hy0 : y ≠ 0 := by rintro rfl; simp at hyp
  have h₁ := div_le' (Nat.mul a.p S) b.p (by exact_mod_cast hq)
  have h₂ := div_le' (Nat.mul a.n S) b.p (by exact_mod_cast hq)
  have h₄ := div_le' (Nat.mul (Nat.add a.p a.n) S) b.p (by exact_mod_cast hq)
  have h₃ := div_le' (Nat.add (Nat.mul a.r S) (Nat.mul (Nat.add (Nat.div (Nat.mul (Nat.add a.p a.n) S) b.p) 1) b.r)) (Nat.sub b.p b.r)
    (Nat.sub_pos_of_lt h)
  simp only [div3,B3.c]
  set P := Nat.div (Nat.mul a.p S) b.p
  set N := Nat.div (Nat.mul a.n S) b.p
  set C := Nat.div (Nat.mul (Nat.add a.p a.n) S) b.p
  set R := Nat.div (Nat.add (Nat.mul a.r S) (Nat.mul (Nat.add C 1) b.r)) (Nat.sub b.p b.r)
  have hsub : ((Nat.sub b.p b.r : Nat):ℝ) = (b.p:ℝ)-b.r := Nat.cast_sub h.le
  rw [hsub] at h₃
  simp only [Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h₁ h₂ h₃ h₄ ⊢
  -- X/Q close to P-N
  have hc : |a.c*S/b.p-((P:ℝ)-N)| ≤ 1 := by
    rw [show a.c*S/b.p-((P:ℝ)-N) = (a.c*S-((P:ℝ)-N)*b.p)/b.p by field_simp; (try ring),abs_div,abs_of_pos hq,div_le_one hq]
    unfold B3.c
    exact abs_le.mpr ⟨by linarith [h₁.1,h₁.2,h₂.1,h₂.2],by linarith [h₁.1,h₁.2,h₂.1,h₂.2]⟩
  have hC : |a.c*S/b.p| ≤ C+1 := by
    rw [abs_div,abs_of_pos hq,div_le_iff₀ hq,abs_mul,abs_of_pos hS]
    nlinarith [h₄.2,mul_le_mul_of_nonneg_right hx hS.le]
  have he : |x/y*S-a.c*S/b.p| ≤ R+2 := by
    rw [show x/y*S-a.c*S/b.p = ((x*S-a.c)*S-a.c*S/b.p*(y*S-b.p))/(y*S) by field_simp; (try ring),abs_div,abs_of_pos hyp,
      div_le_iff₀ hyp]
    have h5 : |(x*S-a.c)*S-a.c*S/b.p*(y*S-b.p)| ≤ a.r*S+(C+1)*b.r := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul,abs_of_pos hS]; exact mul_le_mul_of_nonneg_right ha hS.le
      · rw [abs_mul]; exact mul_le_mul hC hb (abs_nonneg _) (by positivity)
    refine h5.trans (h₃.2.trans ?_)
    have hR : (0:ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith
  have := abs_sub_le (x/y*S) (a.c*S/b.p) ((P:ℝ)-N)
  linarith
theorem B3.Holds.frac {k d : Nat} (ha : a.Holds x) (hd : 0 < d) : (frac a k d).Holds (x*(k/d)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h₁ := div_le' (Nat.mul a.p k) d hd
  have h₂ := div_le' (Nat.mul a.n k) d hd
  have h₃ := div_le' (Nat.mul a.r k) d hd
  unfold B3.Holds B3.c at *
  simp only [Wits.Gaussian.V14.Red.EP.frac]
  set P := Nat.div (Nat.mul a.p k) d
  set N := Nat.div (Nat.mul a.n k) d
  set R := Nat.div (Nat.mul a.r k) d
  simp only [Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h₁ h₂ h₃ ⊢
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have h := abs_le.mp ha
  have e₁ := mul_le_mul_of_nonneg_right h.1 hk
  have e₂ := mul_le_mul_of_nonneg_right h.2 hk
  refine le_of_mul_le_mul_right ?_ hd'
  rw [show ∀ t:ℝ, |t| *(d:ℝ) = |t*d| from fun t => by rw [abs_mul,abs_of_pos hd'],sub_mul,show x*(k/d)*S*d = x*S*k by field_simp; (try ring)]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
/-- force and normalise a ball -/
def fz {α : Type} (b : B3) (k : B3 → α) : α :=
  bnd (Nat.sub b.p b.n) fun p => bnd (Nat.sub b.n b.p) fun n => bnd b.r fun r => k ⟨p,n,r⟩
def nrm (b : B3) : B3 := ⟨Nat.sub b.p b.n,Nat.sub b.n b.p,b.r⟩
theorem fz_eq {α : Type} (b : B3) (k : B3 → α) : fz b k = k (nrm b) := by
  simp only [fz,bnd_eq]; rfl
theorem nrm_c (b : B3) : (nrm b).c = b.c := by
  unfold nrm B3.c
  rcases Nat.le_total b.p b.n with h|h
  · rw [show Nat.sub b.p b.n = 0 from Nat.sub_eq_zero_of_le h,show ((Nat.sub b.n b.p : Nat):ℝ) = (b.n:ℝ)-b.p from Nat.cast_sub h]; simp
  · rw [show Nat.sub b.n b.p = 0 from Nat.sub_eq_zero_of_le h,show ((Nat.sub b.p b.n : Nat):ℝ) = (b.p:ℝ)-b.n from Nat.cast_sub h]; simp
theorem nrm_abs (b : B3) : ((nrm b).p:ℝ)+(nrm b).n = |b.c| := by
  unfold nrm B3.c
  rcases Nat.le_total b.p b.n with h|h
  · have h' : (b.p:ℝ) ≤ b.n := by exact_mod_cast h
    rw [show Nat.sub b.p b.n = 0 from Nat.sub_eq_zero_of_le h,show ((Nat.sub b.n b.p : Nat):ℝ) = (b.n:ℝ)-b.p from Nat.cast_sub h,
      abs_of_nonpos (by linarith)]; simp
  · have h' : (b.n:ℝ) ≤ b.p := by exact_mod_cast h
    rw [show Nat.sub b.n b.p = 0 from Nat.sub_eq_zero_of_le h,show ((Nat.sub b.p b.n : Nat):ℝ) = (b.p:ℝ)-b.n from Nat.cast_sub h,
      abs_of_nonneg (by linarith)]; simp
theorem B3.Holds.nrm (h : b.Holds x) : (nrm b).Holds x := by
  unfold B3.Holds at *; rwa [nrm_c]
end Wits.Gaussian.V14.Red.EP
end

/-! ### EC -/
section
set_option maxHeartbeats 4000000
set_option autoImplicit false
/-! Endpoint matrix, part 2: one cell of the source. Everything is written relative to the centre of the cell. -/
open Finset
namespace Wits.Gaussian.V14.Red.EP
noncomputable section
def Ex (z : ℝ) : ℝ := ∑ r ∈ range 7, z^r/(r.factorial:ℝ)
def cc (d : ℝ) : ℝ := 1-d^2/2+d^4/8
theorem Ex_err {z Z : ℝ} (h : |z| ≤ Z) (hZ : Z ≤ 1.26) : |Real.exp z-Ex z| ≤ Z^7/2520 := by
  have hz : 0 ≤ Z := (abs_nonneg z).trans h
  have h₁ : ‖(z:ℂ)‖/((7:ℕ).succ:ℝ) ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; norm_num; linarith
  have h₂ := Complex.exp_bound' h₁
  have h₃ : Complex.exp (z:ℂ)-∑ m ∈ range 7, (z:ℂ)^m/(m.factorial:ℂ) = ((Real.exp z-Ex z:ℝ):ℂ) := by
    unfold Ex; push_cast; rfl
  rw [h₃,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at h₂
  refine h₂.trans ?_
  have h₄ : |z|^7 ≤ Z^7 := pow_le_pow_left₀ (abs_nonneg _) h _
  have h₅ : ((Nat.factorial 7:ℕ):ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [h₅]
  linarith
theorem exp_low {z : ℝ} (h : |z| ≤ 1.26) : 0.283 ≤ Real.exp z := by
  have h₁ : Real.exp (-1.26) ≤ Real.exp z := Real.exp_le_exp.mpr (by linarith [(abs_le.mp h).1])
  refine le_trans ?_ h₁
  rw [show (-1.26:ℝ) = -0.63+-0.63 by norm_num,Real.exp_add]
  have h₂ := Ex_err (z:=-0.63) (Z:=0.63) (by rw [abs_of_neg] <;> norm_num) (by norm_num)
  have h₃ : 0.5325 ≤ Ex (-0.63)-0.63^7/2520 := by unfold Ex; norm_num [sum_range_succ,Nat.factorial]
  have h₄ : 0.5325 ≤ Real.exp (-0.63) := by linarith [(abs_le.mp h₂).1]
  nlinarith
/-- relative error of one source atom -/
def etaR (σ δ x : ℝ) : ℝ := 1.02*(σ*(|x|+δ))+(|x| *δ)^7/670+1/10^6
theorem Ex_rel {z Z : ℝ} (h : |z| ≤ Z) (hZ : Z ≤ 1.26) : 0.27 ≤ Ex z ∧ |Real.exp z-Ex z| ≤ Z^7/680*Ex z := by
  have hz : 0 ≤ Z := (abs_nonneg z).trans h
  have h₁ := Ex_err h hZ
  have h₂ := exp_low (h.trans hZ)
  have h₃ : Z^7 ≤ 1.26^7 := pow_le_pow_left₀ hz hZ _
  have h₅ : (0:ℝ) ≤ Z^7 := by positivity
  have h₄ : 0.27 ≤ Ex z := by
    have := (abs_le.mp h₁).2
    norm_num at h₃
    linarith
  exact ⟨h₄,h₁.trans (by nlinarith)⟩
theorem cc_rel {d : ℝ} (hd : |d| ≤ 0.1375) : 0.99 ≤ cc d ∧ |Real.exp (-(d^2/2))-cc d| ≤ 1/(4*10^6)*cc d := by
  have h₀ : d^2 ≤ 0.1375^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have h₁ : 0 ≤ d^2 := sq_nonneg d
  have h₂ := Real.exp_bound (x:=-(d^2/2)) (by rw [abs_neg,abs_of_nonneg (by positivity)]; norm_num at h₀ ⊢; linarith) (n:=3) (by norm_num)
  have h₃ : ∑ m ∈ range 3, (-(d^2/2))^m/(m.factorial:ℝ) = cc d := by unfold cc; norm_num [sum_range_succ,Nat.factorial]; ring
  rw [h₃,abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ d^2/2)] at h₂
  have h₄ : 0.99 ≤ cc d := by unfold cc; norm_num at h₀; nlinarith [sq_nonneg (d^2)]
  refine ⟨h₄,h₂.trans ?_⟩
  have h₅ : (d^2/2)^3 ≤ (0.1375^2/2)^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  norm_num [Nat.factorial] at h₅ ⊢
  nlinarith
theorem exp_near {w W : ℝ} (h : |w| ≤ W) (hW : W ≤ 0.0091) : |Real.exp w-1| ≤ 1.0091*W := by
  have h₁ := Real.abs_exp_sub_one_sub_id_le (x:=w) (h.trans (by linarith))
  have h₂ : 0 ≤ W := (abs_nonneg _).trans h
  have h₃ : w^2 ≤ W*W := by rw [← sq_abs,sq]; exact mul_self_le_mul_self (abs_nonneg _) h
  have h₄ := abs_add_le (Real.exp w-1-w) w
  rw [sub_add_cancel] at h₄
  nlinarith
theorem three {a b c a' b' c' p q r : ℝ} (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hc' : 0 ≤ c')
    (ha : |a-a'| ≤ p*a') (hb : |b-b'| ≤ q*b') (hc : |c-c'| ≤ r*c') (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    |a*b*c-a'*b'*c'| ≤ ((1+p)*(1+q)*(1+r)-1)*(a'*b'*c') := by
  have h₁ : |a| ≤ (1+p)*a' := by
    have := abs_add_le (a-a') a'; rw [sub_add_cancel,abs_of_nonneg ha'] at this; linarith
  have h₂ : |b| ≤ (1+q)*b' := by
    have := abs_add_le (b-b') b'; rw [sub_add_cancel,abs_of_nonneg hb'] at this; linarith
  rw [show a*b*c-a'*b'*c' = a*b*(c-c')+(a*(b-b')*c'+(a-a')*b'*c') by ring]
  refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
  simp only [abs_mul,abs_of_nonneg hb',abs_of_nonneg hc']
  have e₁ : |a| *|b| *|c-c'| ≤ (1+p)*a'*((1+q)*b')*(r*c') := by gcongr
  have e₂ : |a| *|b-b'| *c' ≤ (1+p)*a'*(q*b')*c' := by gcongr
  have e₃ : |a-a'| *b'*c' ≤ p*a'*b'*c' := by gcongr
  nlinarith
/-- the atom `exp (x d - d^2/2)` against its polynomial -/
theorem atom {σ δ x d d' : ℝ} (hx : |x| *δ ≤ 1.26) (hd : |d-d'| ≤ σ) (hd' : |d'|+σ ≤ δ) (hδ : δ ≤ 0.1375)
    (hs : σ*(|x|+δ) ≤ 0.009) :
    0 < cc d'*Ex (x*d') ∧ |Real.exp (x*d-d^2/2)-cc d'*Ex (x*d')| ≤ etaR σ δ x*(cc d'*Ex (x*d')) := by
  have hσ : 0 ≤ σ := (abs_nonneg _).trans hd
  have hd₁ : |d'| ≤ δ := by linarith
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hd₁
  have h₁ := Ex_rel (z:=x*d') (Z:=|x| *δ) (by rw [abs_mul]; gcongr) hx
  have h₂ := cc_rel (hd₁.trans hδ)
  have hw : |(d-d')*(x-(d+d')/2)| ≤ σ*(|x|+δ) := by
    rw [abs_mul]
    refine mul_le_mul hd ?_ (abs_nonneg _) hσ
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    have : |d| ≤ δ := by have := abs_add_le (d-d') d'; rw [sub_add_cancel] at this; linarith
    rw [abs_div,abs_two]
    have := abs_add_le d d'
    linarith
  have h₃ := exp_near hw (by linarith)
  have he : Real.exp (x*d-d^2/2) = Real.exp (x*d')*Real.exp (-(d'^2/2))*Real.exp ((d-d')*(x-(d+d')/2)) := by
    rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  have hp : 0 < cc d'*Ex (x*d') := mul_pos (by linarith [h₂.1]) (by linarith [h₁.1])
  refine ⟨hp,?_⟩
  have hZ : 0 ≤ |x| *δ := by positivity
  have hZ7 : (|x| *δ)^7 ≤ 1.26^7 := pow_le_pow_left₀ hZ hx _
  have hZ70 : 0 ≤ (|x| *δ)^7 := by positivity
  have hW : 0 ≤ σ*(|x|+δ) := by positivity
  have h := three (a:=Real.exp (x*d')) (b:=Real.exp (-(d'^2/2))) (c:=Real.exp ((d-d')*(x-(d+d')/2)))
    (a':=Ex (x*d')) (b':=cc d') (c':=1) (r:=1.0091*(σ*(|x|+δ))) (by linarith [h₁.1]) (by linarith [h₂.1]) zero_le_one h₁.2 h₂.2
    (by rw [mul_one]; exact h₃) (by positivity) (by norm_num) (by positivity)
  rw [he,show cc d'*Ex (x*d') = Ex (x*d')*cc d'*1 by ring]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by rw [mul_one,mul_comm]; exact hp.le))
  unfold etaR
  set W := σ*(|x|+δ)
  set Z := (|x| *δ)^7
  norm_num at hZ7 ⊢
  nlinarith [mul_nonneg hZ70 hW]
end
end Wits.Gaussian.V14.Red.EP
end

/-! ### EQe -/
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
/-! Endpoint matrix, part 30: linear combinations with intervals (pure algebra). -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
def exX (x : Fin 13 → Fin 3 → ℝ) (n : ℕ) (k : Fin 3) : ℝ := if h : n < 13 then x ⟨n,h⟩ k else 0
theorem pick (n : ℕ) (f : Fin 13 → ℝ) (N : ℝ) : ∑ c : Fin 13, f c*(if n = (c:ℕ) then N else 0) = (if h : n < 13 then f ⟨n,h⟩ else 0)*N := by
  split
  · rename_i h
    rw [sum_eq_single ⟨n,h⟩ (fun c _ hc => by rw [if_neg (fun e => hc (Fin.ext e.symm)),mul_zero]) (fun h' => absurd (mem_univ _) h'),if_pos rfl]
  · rename_i h
    rw [zero_mul]; exact sum_eq_zero fun c _ => by rw [if_neg (by omega),mul_zero]
section
variable {n : Fin 2 → Fin 2 → ℕ} {x : Fin 13 → Fin 3 → ℝ} {ε κ μ : Fin 3 → ℝ} {S φ : Fin 13 → Fin 3 → ℝ} {N A ρ L : Fin 2 → Fin 2 → Fin 3 → ℝ}
theorem combo (hκ : ∀ k, |1+ε k| ≤ κ k) (hμ : ∀ k, |ε k| ≤ μ k)
    (h₁ : ∀ c k, |S c k-∑ e, ∑ p, if n e p = (c:ℕ) then N e p k else 0| ≤ φ c k)
    (h₂ : ∀ e p k, n e p < 13 → |N e p k-A e p k| ≤ ρ e p k ∧ |A e p k| ≤ L e p k) :
    |∑ c, ∑ k, x c k*(1+ε k)*S c k-∑ e, ∑ p, ∑ k, exX x (n e p) k*A e p k| ≤
      ∑ c, ∑ k, |x c k| *(κ k*φ c k)+∑ e, ∑ p, ∑ k, |exX x (n e p) k| *(κ k*ρ e p k+μ k*L e p k) ∧
    |∑ e, ∑ p, ∑ k, exX x (n e p) k*A e p k| ≤ ∑ e, ∑ p, ∑ k, |exX x (n e p) k| *L e p k := by
  have hz (e p k) (h : ¬n e p < 13) : exX x (n e p) k = 0 := dif_neg h
  constructor
  · have e₁ : ∑ c, ∑ k, x c k*(1+ε k)*S c k = ∑ c, ∑ k, x c k*(1+ε k)*(S c k-∑ e, ∑ p, if n e p = (c:ℕ) then N e p k else 0)+
        ∑ e, ∑ p, ∑ k, exX x (n e p) k*(1+ε k)*N e p k := by
      have e₂ : ∑ e, ∑ p, ∑ k, exX x (n e p) k*(1+ε k)*N e p k = ∑ c, ∑ k, x c k*(1+ε k)*∑ e, ∑ p, if n e p = (c:ℕ) then N e p k else 0 := by
        have : ∀ e p k, exX x (n e p) k*(1+ε k)*N e p k = ∑ c : Fin 13, x c k*(1+ε k)*(if n e p = (c:ℕ) then N e p k else 0) := by
          intro e p k; rw [pick (n e p) (fun c => x c k*(1+ε k))]; unfold exX
          split <;> simp
        simp only [this,mul_sum]
        simp only [Fin.sum_univ_two,Fin.sum_univ_three,← sum_add_distrib]
        exact sum_congr rfl fun c _ => by ring
      rw [e₂,← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
    rw [e₁,add_sub_assoc]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_))
      rw [abs_mul,abs_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hκ k) (h₁ c k) (abs_nonneg _) ((abs_nonneg _).trans (hκ k))) (abs_nonneg _)
    · simp only [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)))
      by_cases h : n e p < 13
      · obtain ⟨g₁,g₂⟩ := h₂ e p k h
        rw [show exX x (n e p) k*(1+ε k)*N e p k-exX x (n e p) k*A e p k = exX x (n e p) k*((1+ε k)*(N e p k-A e p k)+ε k*A e p k) by ring,abs_mul]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul (hκ k) g₁ (abs_nonneg _) ((abs_nonneg _).trans (hκ k))
        · rw [abs_mul]; exact mul_le_mul (hμ k) g₂ (abs_nonneg _) ((abs_nonneg _).trans (hμ k))
      · rw [hz e p k h]; simp
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)))
    by_cases h : n e p < 13
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h₂ e p k h).2 (abs_nonneg _)
    · rw [hz e p k h]; simp
end
/-- flat index of the twelve near functionals -/
def eI (m : ℕ) : ℕ := m/6
def pI (m : ℕ) : ℕ := m/3%2
def kI (m : ℕ) : ℕ := m%3
theorem flat (g : ℕ → ℕ → ℕ → ℝ) : ∑ m ∈ range 12, g (eI m) (pI m) (kI m) = ∑ e : Fin 2, ∑ p : Fin 2, ∑ k : Fin 3, g e p k := by
  simp only [Fin.sum_univ_two,Fin.sum_univ_three,sum_range_succ,range_zero,sum_empty]
  norm_num [eI,pI,kI]; ring
/-- the last estimate of a node entry, all constants as letters -/
theorem fin_node {raw l uf q W W0 R1 w1 N D P n Dl rr w R Z a g T40 T80 T64 T36 T4 E : ℝ} (hl : l = n/T80) (hn : 0 < n) (h8 : 0 < T80) (hP : 0 < P) (hD : 0 < D) (hE : 0 < E)
    (h6 : 0 < T64) (h3 : 0 < T36) (h4 : 0 < T4) (hN : 0 ≤ N) (h : l*raw = q/25-uf/125*W) (hW : |W-W0| ≤ R1) (hw : |W0| ≤ w1) (hu : N/D ≤ uf ∧ uf ≤ (N+1)/D)
    (hDl : Dl = D*125*n*E*T64) (hr : R1 = rr/(E*(T64*T36)*T4)) (hw' : w1 = w/(E*T64))
    (hR : (N+1)*P*T80*rr+P*T80*w*T36*T4 ≤ (R-2)*(Dl*T36*T4))
    (ha : |q*P/(25*l)-a| ≤ 1/T40) (hg : |N/D*P/(125*l)*W0-g| ≤ 1.2/T40) (h40 : 1000 ≤ T40) (hZ : |Z-(a-g)| ≤ 1) : |raw*P-Z| ≤ R := by
  have hl' : 0 < l := by rw [hl]; positivity
  have e : raw*P = q*P/(25*l)-uf*(P/(125*l))*W := by
    have : raw = (q/25-uf/125*W)/l := by rw [← h]; field_simp
    rw [this]; field_simp; (try ring)
  have hK : 0 < P/(125*l) := by positivity
  have hw1 : 0 ≤ w1 := (abs_nonneg _).trans hw
  have hR1 : 0 ≤ R1 := (abs_nonneg _).trans hW
  have hu0 : 0 ≤ uf := (div_nonneg hN hD.le).trans hu.1
  have h₁ : |uf*(P/(125*l))*W-N/D*P/(125*l)*W0| ≤ (N+1)/D*(P/(125*l))*R1+1/D*(P/(125*l))*w1 := by
    rw [show uf*(P/(125*l))*W-N/D*P/(125*l)*W0 = uf*(P/(125*l))*(W-W0)+(uf-N/D)*(P/(125*l))*W0 by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (by positivity)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hu.2 hK.le) hW (abs_nonneg _) (by positivity)
    · rw [abs_mul,abs_mul,abs_of_pos hK]
      refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hK.le) hw (abs_nonneg _) (by positivity)
      rw [abs_of_nonneg (by linarith [hu.1])]; have := hu.2; rw [add_div] at this; linarith
  have h₂ : (N+1)/D*(P/(125*l))*R1+1/D*(P/(125*l))*w1 ≤ R-2 := by
    have hp : 0 < Dl*T36*T4 := by rw [hDl]; positivity
    rw [show (N+1)/D*(P/(125*l))*R1+1/D*(P/(125*l))*w1 = ((N+1)*P*T80*rr+P*T80*w*T36*T4)/(Dl*T36*T4) by rw [hr,hw',hDl,hl]; field_simp; (try ring),div_le_iff₀ hp]
    exact hR
  have h₃ : 1/T40 ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) h40
  have h₄ : 1.2/T40 ≤ 1.2/1000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h40
  rw [e]
  rw [abs_le] at ha hg hZ h₁ ⊢
  constructor <;> linarith [ha.1,ha.2,hg.1,hg.2,hZ.1,hZ.2,h₁.1,h₁.2]
end Wits.Gaussian.V14.Red.EP
end
end

/-! ### R17Pack -/
section
/-! E.17, risk tables by an analytic mesh, step 12: all weighted sums of a row from a few products of
packed integers (after `corr_ok` of the E.17 reduction). -/
namespace Wits.Gaussian.V14.R17
open Finset Polynomial
set_option autoImplicit false

theorem digit_sum {b : ℕ} (d : ℕ → ℕ) (hd : ∀ k, d k < b) (n m : ℕ) (hm : m < n) :
    (∑ k ∈ range n, d k*b^k)/b^m%b = d m := by
  induction m generalizing n d with
  | zero =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
    rw [sum_range_succ',pow_zero,Nat.div_one,mul_one]
    have e : ∑ k ∈ range n, d (k+1)*b^(k+1) = b*∑ k ∈ range n, d (k+1)*b^k := by
      rw [mul_sum];exact sum_congr rfl fun _ _ => by ring
    rw [e,Nat.mul_add_mod,Nat.mod_eq_of_lt (hd 0)]
  | succ m ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt hm))
    have hb : 0 < b := (Nat.zero_le _).trans_lt (hd 0)
    have e : ∑ k ∈ range (n+1), d k*b^k = d 0+b*∑ k ∈ range n, d (k+1)*b^k := by
      rw [sum_range_succ',mul_sum,add_comm,pow_zero,mul_one]
      exact congrArg _ (sum_congr rfl fun _ _ => by ring)
    rw [e,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt (hd 0),zero_add]
    exact ih (fun k => d (k+1)) (fun k => hd _) n (by omega)

/-- Every number below `b^n` is the sum of its digits. -/
theorem digits_eq {b : ℕ} (hb : 0 < b) : ∀ (n T : ℕ), T < b^n → T = ∑ j ∈ range n, T/b^j%b*b^j
  | 0,T,h => by simpa using h
  | n+1,T,h => by
    have h₁ : T/b < b^n := by rw [Nat.div_lt_iff_lt_mul hb,←pow_succ];exact h
    have ih := digits_eq hb n (T/b) h₁
    rw [sum_range_succ']
    have e : ∑ k ∈ range n, T/b^(k+1)%b*b^(k+1) = b*∑ k ∈ range n, T/b/b^k%b*b^k := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.div_div_eq_div_mul,←pow_succ'];ring
    rw [e,←ih,pow_zero,Nat.div_one,mul_one]
    exact (Nat.div_add_mod T b).symm

/-- `Q` products at once; the weights are packed in reverse. -/
theorem corr_all {b A : ℕ} (Q : ℕ) (T w : ℕ → ℕ → ℕ) (M N s : ℕ) (hN : 0 < N) (hs : s+N ≤ M)
    (hT : ∀ q j, T q j ≤ A) (hb : (∑ q ∈ range Q, ∑ i ∈ range N, w q i)*A < b) :
    (∑ q ∈ range Q, (∑ j ∈ range M, T q j*b^j)*(∑ i ∈ range N, w q i*b^(N-1-i)))/b^(N-1+s)%b = ∑ q ∈ range Q, ∑ i ∈ range N, w q i*T q (i+s) := by
  let P : ℕ → ℕ[X] := fun q => (∑ i ∈ range N, C (w q i)*X^(N-1-i))*(∑ j ∈ range M, C (T q j)*X^j)
  have hc (q k : ℕ) : (P q).coeff k = ∑ i ∈ range N, w q i*(if N-1-i ≤ k then (if k-(N-1-i) < M then T q (k-(N-1-i)) else 0) else 0) := by
    simp only [P]
    rw [sum_mul,finsetSum_coeff]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul']
    congr 1
    split_ifs with h₁ h₂
    · simp [finsetSum_coeff,coeff_C_mul,coeff_X_pow,h₂]
    · simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow]
      exact sum_eq_zero fun j hj => by
        rw [if_neg (by have := mem_range.mp hj;omega),mul_zero]
    · rfl
  have hd (k : ℕ) : (∑ q ∈ range Q, P q).coeff k < b := by
    rw [finsetSum_coeff]
    refine lt_of_le_of_lt ?_ hb
    rw [sum_mul]
    refine sum_le_sum fun q _ => ?_
    rw [hc,sum_mul]
    refine sum_le_sum fun i _ => Nat.mul_le_mul_left (w q i) ?_
    split_ifs <;> first | exact hT _ _ | exact Nat.zero_le _
  have he : ∑ q ∈ range Q, (∑ j ∈ range M, T q j*b^j)*(∑ i ∈ range N, w q i*b^(N-1-i)) = (∑ q ∈ range Q, P q).eval b := by
    rw [eval_finsetSum]
    refine sum_congr rfl fun q _ => ?_
    simp only [P]
    rw [eval_mul,mul_comm]
    simp [eval_finsetSum]
  rw [he,eval_eq_sum_range' (show (∑ q ∈ range Q, P q).natDegree < (∑ q ∈ range Q, P q).natDegree+1+(N+s) by omega),digit_sum _ hd _ _ (by omega),finsetSum_coeff]
  refine sum_congr rfl fun q _ => ?_
  rw [hc]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [if_pos (by omega),show N-1+s-(N-1-i) = i+s by omega,if_pos (by omega)]

def B96 : ℕ := 79228162514264337593543950336
def M96 : ℕ := 79228162514264337593543950335
theorem B96_eq : B96 = 2^96 := by unfold B96;norm_num
theorem M96_eq : M96 = 2^96-1 := by unfold M96;norm_num
/-- Digit `d` in base `2^96`. -/
def dig (X d : ℕ) : ℕ := Nat.land (Nat.shiftRight X (Nat.mul 96 d)) M96
theorem dig_eq (X d : ℕ) : dig X d = X/B96^d%B96 := by
  unfold dig
  rw [show Nat.land (Nat.shiftRight X (Nat.mul 96 d)) M96 = (X >>> (96*d)) &&& M96 from rfl,M96_eq,Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow,pow_mul,B96_eq]
theorem shl96 (X : ℕ) : Nat.shiftLeft X 96 = X*B96 := by rw [B96_eq];exact Nat.shiftLeft_eq X 96

end Wits.Gaussian.V14.R17
end

/-! ### RA -/
section
/-! Lane D, real part A: sums of `exp (-|d|)` times a polynomial over points with spacing 1/135; the tail of the exponential series. -/
set_option autoImplicit false
namespace PanD.R
open Real Finset

/-- one side, by telescoping -/
theorem side_step {d P0 P1 P2 : ℝ} (hd : 0 ≤ d) (h0 : 0 ≤ P0) (h1 : 0 ≤ P1) (h2 : 0 ≤ P2) :
    let C := 1.0038*P2; let B := 1.0038*(P1+2*C); let A := 1.0038*(P0+B+C/135)
    1/135*(exp (-d)*(P0+P1*d+P2*d^2)) ≤ exp (-d)*(A+B*d+C*d^2)-exp (-(d+1/135))*(A+B*(d+1/135)+C*(d+1/135)^2) := by
  intro C B A
  have hC : 0 ≤ C := by positivity
  have hB : 0 ≤ B := by positivity
  have hA : 0 ≤ A := by positivity
  have e : exp (-(d+1/135)) = exp (-d)*exp (-(1/135)) := by rw [←exp_add]; congr 1; ring
  have q₁ : exp (-(1/135:ℝ)) ≤ 1-1/135+(1/135)^2/2 := by
    have h := Real.exp_bound' (x:=1/135) (by norm_num) (by norm_num) (n:=1) (by norm_num)
    have h' : 1+(1/135:ℝ)+(1/135)^2/2 ≤ exp (1/135) := Real.quadratic_le_exp_of_nonneg (by norm_num)
    rw [exp_neg]
    refine inv_le_of_inv_le₀ (by norm_num) (le_trans ?_ h')
    norm_num
  have q₂ : 0 < exp (-(1/135:ℝ)) := exp_pos _
  have q₃ : exp (-(1/135:ℝ)) ≤ 1 := by linarith [q₁,show (1:ℝ)-1/135+(1/135)^2/2 ≤ 1 by norm_num]
  rw [e,mul_assoc (exp (-d)),←mul_sub,show 1/135*(exp (-d)*(P0+P1*d+P2*d^2)) = exp (-d)*(1/135*(P0+P1*d+P2*d^2)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  set q := exp (-(1/135:ℝ))
  have k₁ : q*(A+B*d+C*d^2) ≤ (1-1/135+(1/135)^2/2)*(A+B*d+C*d^2) := mul_le_mul_of_nonneg_right q₁ (by positivity)
  have k₂ : q*(B/135+2*C*d/135+C/135^2) ≤ 1*(B/135+2*C*d/135+C/135^2) := mul_le_mul_of_nonneg_right q₃ (by positivity)
  have e₂ : q*(A+B*(d+1/135)+C*(d+1/135)^2) = q*(A+B*d+C*d^2)+q*(B/135+2*C*d/135+C/135^2) := by ring
  rw [e₂]
  have c₂ : P2*d^2 ≤ (1-1/270)*(C*d^2) := by
    have : (1-1/270)*(C*d^2) = ((1-1/270)*1.0038)*(P2*d^2) := by simp only [C]; ring
    rw [this]; have : 0 ≤ P2*d^2 := by positivity
    nlinarith
  have c₁ : (P1+2*C)*d ≤ (1-1/270)*(B*d) := by
    have : (1-1/270)*(B*d) = ((1-1/270)*1.0038)*((P1+2*C)*d) := by simp only [B]; ring
    rw [this]; have : 0 ≤ (P1+2*C)*d := by positivity
    nlinarith
  have c₀ : P0+B+C/135 ≤ (1-1/270)*A := by
    have : (1-1/270)*A = ((1-1/270)*1.0038)*(P0+B+C/135) := by simp only [A]; ring
    rw [this]; have : 0 ≤ P0+B+C/135 := by positivity
    nlinarith
  nlinarith
/-- points `j/135-θ ≥ 0`, `j` from a finite set -/
theorem side_sum (S : Finset ℤ) (θ : ℝ) {P0 P1 P2 : ℝ} (h0 : 0 ≤ P0) (h1 : 0 ≤ P1) (h2 : 0 ≤ P2) (hS : ∀ j ∈ S, 0 ≤ (j:ℝ)/135-θ) :
    ∑ j ∈ S, 1/135*(exp (-((j:ℝ)/135-θ))*(P0+P1*((j:ℝ)/135-θ)+P2*((j:ℝ)/135-θ)^2)) ≤ 1.016*(P0+P1+2*P2) := by
  set C := 1.0038*P2 with hC
  set B := 1.0038*(P1+2*C) with hB
  set A := 1.0038*(P0+B+C/135) with hA
  have hC0 : 0 ≤ C := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hA0 : 0 ≤ A := by positivity
  set T : ℝ → ℝ := fun d => exp (-d)*(A+B*d+C*d^2)
  set j₀ : ℤ := ⌈135*θ⌉
  have hj₀ : ∀ j ∈ S, j₀ ≤ j := fun j hj => Int.ceil_le.mpr (by have := hS j hj; linarith)
  have hstart : 0 ≤ (j₀:ℝ)/135-θ := by have := Int.le_ceil (135*θ); simp only [j₀]; linarith
  have hT : ∀ d, 0 ≤ d → T d ≤ A := by
    intro d hd
    have h₁ := Real.quadratic_le_exp_of_nonneg hd
    have h₂ : A+B*d+C*d^2 ≤ A*exp d := by
      have b₁ : B ≤ A := by simp only [hA]; nlinarith [show 0 ≤ C/135 by positivity]
      have b₂ : 2*C ≤ A := by nlinarith
      have := mul_le_mul_of_nonneg_left h₁ hA0
      nlinarith [mul_le_mul_of_nonneg_right b₁ hd,mul_le_mul_of_nonneg_right b₂ (sq_nonneg d)]
    calc T d ≤ exp (-d)*(A*exp d) := mul_le_mul_of_nonneg_left h₂ (exp_pos _).le
      _ = A := by rw [mul_comm A,←mul_assoc,←exp_add,neg_add_cancel,exp_zero,one_mul]
  have hT0 : ∀ d, 0 ≤ d → 0 ≤ T d := fun d hd => by simp only [T]; positivity
  -- telescoping
  have hN : ∀ N : ℕ, ∑ i ∈ range N, 1/135*(exp (-(((j₀:ℝ)+i)/135-θ))*(P0+P1*(((j₀:ℝ)+i)/135-θ)+P2*(((j₀:ℝ)+i)/135-θ)^2)) ≤
      T ((j₀:ℝ)/135-θ)-T (((j₀:ℝ)+N)/135-θ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      have hd : 0 ≤ ((j₀:ℝ)+N)/135-θ := by have : (0:ℝ) ≤ N := Nat.cast_nonneg _; linarith
      have := side_step hd h0 h1 h2
      (try dsimp only at this)
      rw [show ((j₀:ℝ)+N)/135-θ+1/135 = ((j₀:ℝ)+(N+1:ℕ))/135-θ by push_cast; ring] at this
      simp only [T,hA,hB,hC] at ih ⊢
      linarith
  obtain ⟨N,hN'⟩ : ∃ N : ℕ, ∀ j ∈ S, j < j₀+N := by
    refine ⟨(∑ j ∈ S, (j-j₀).toNat)+1,fun j hj => ?_⟩
    have := single_le_sum (f:=fun j => (j-j₀).toNat) (fun _ _ => Nat.zero_le _) hj
    have h' := Int.self_le_toNat (j-j₀)
    push_cast
    have : ((j-j₀).toNat:ℤ) ≤ ∑ j ∈ S, ((j-j₀).toNat:ℤ) := by exact_mod_cast this
    linarith
  have hsub : S ⊆ (range N).image (fun i : ℕ => j₀+(i:ℤ)) := fun j hj => by
    rw [mem_image]
    refine ⟨(j-j₀).toNat,?_,?_⟩
    · rw [mem_range]; have := hN' j hj; have := hj₀ j hj; omega
    · have := hj₀ j hj; omega
  refine (sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => ?_).trans ?_
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    have : 0 ≤ ((j₀+(i:ℤ):ℤ):ℝ)/135-θ := by push_cast; have : (0:ℝ) ≤ i := Nat.cast_nonneg _; linarith
    positivity
  · rw [sum_image (by intro a _ b _ h; simpa using h)]
    push_cast
    refine (hN N).trans ?_
    have g₁ := hT _ hstart
    have g₂ := hT0 (((j₀:ℝ)+N)/135-θ) (by have : (0:ℝ) ≤ N := Nat.cast_nonneg _; linarith)
    have g₃ : A ≤ 1.016*(P0+P1+2*P2) := by simp only [hA,hB,hC]; nlinarith
    linarith
/-- **both sides** -/
theorem exp_sum (S : Finset ℤ) (θ : ℝ) {P0 P1 P2 : ℝ} (h0 : 0 ≤ P0) (h1 : 0 ≤ P1) (h2 : 0 ≤ P2) :
    ∑ j ∈ S, 1/135*(exp (-|(j:ℝ)/135-θ|)*(P0+P1*|(j:ℝ)/135-θ|+P2*|(j:ℝ)/135-θ|^2)) ≤ 2.032*(P0+P1+2*P2) := by
  classical
  rw [←sum_filter_add_sum_filter_not S (fun j : ℤ => 0 ≤ (j:ℝ)/135-θ)]
  have a := side_sum (S.filter fun j : ℤ => 0 ≤ (j:ℝ)/135-θ) θ h0 h1 h2 (fun j hj => (mem_filter.mp hj).2)
  have b := side_sum ((S.filter fun j : ℤ => ¬0 ≤ (j:ℝ)/135-θ).image Neg.neg) (-θ) h0 h1 h2 (fun j hj => by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := (mem_filter.mp hi).2; push_cast; push_neg at this; linarith)
  rw [sum_image (by intro a _ b _ h; simpa using h)] at b
  have e₁ : ∀ j ∈ S.filter (fun j : ℤ => 0 ≤ (j:ℝ)/135-θ), 1/135*(exp (-|(j:ℝ)/135-θ|)*(P0+P1*|(j:ℝ)/135-θ|+P2*|(j:ℝ)/135-θ|^2)) =
      1/135*(exp (-((j:ℝ)/135-θ))*(P0+P1*((j:ℝ)/135-θ)+P2*((j:ℝ)/135-θ)^2)) := fun j hj => by rw [abs_of_nonneg (mem_filter.mp hj).2]
  have e₂ : ∀ j ∈ S.filter (fun j : ℤ => ¬0 ≤ (j:ℝ)/135-θ), 1/135*(exp (-|(j:ℝ)/135-θ|)*(P0+P1*|(j:ℝ)/135-θ|+P2*|(j:ℝ)/135-θ|^2)) =
      1/135*(exp (-(((-j:ℤ):ℝ)/135- -θ))*(P0+P1*(((-j:ℤ):ℝ)/135- -θ)+P2*(((-j:ℤ):ℝ)/135- -θ)^2)) := fun j hj => by
    have := (mem_filter.mp hj).2
    push_neg at this
    rw [abs_of_neg this,show (((-j:ℤ):ℝ)/135- -θ) = -((j:ℝ)/135-θ) by push_cast; ring]
  rw [sum_congr rfl e₁,sum_congr rfl e₂]
  linarith
/-- points at distance at least `D` -/
theorem exp_tail (S : Finset ℤ) (θ : ℝ) {D P0 P1 : ℝ} (hD : 0 ≤ D) (h0 : 0 ≤ P0) (h1 : 0 ≤ P1) (hS : ∀ j ∈ S, D ≤ |(j:ℝ)/135-θ|) :
    ∑ j ∈ S, 1/135*(exp (-|(j:ℝ)/135-θ|)*(P0+P1*|(j:ℝ)/135-θ|)) ≤ exp (-D)*(2.032*(P0+P1*(D+1))) := by
  classical
  have key : ∀ x : ℝ, 1/135*(exp (-x)*(P0+P1*x)) = exp (-D)*(1/135*(exp (-(x-D))*((P0+P1*D)+P1*(x-D)+0*(x-D)^2))) := fun x => by
    rw [show exp (-x) = exp (-D)*exp (-(x-D)) by rw [←exp_add]; congr 1; ring]; ring
  have hq : 0 ≤ P0+P1*D := by positivity
  rw [←sum_filter_add_sum_filter_not S (fun j : ℤ => 0 ≤ (j:ℝ)/135-θ)]
  have a := side_sum (S.filter fun j : ℤ => 0 ≤ (j:ℝ)/135-θ) (θ+D) hq h1 le_rfl (fun j hj => by
    have h := mem_filter.mp hj; have := hS j h.1; rw [abs_of_nonneg h.2] at this; linarith)
  have b := side_sum ((S.filter fun j : ℤ => ¬0 ≤ (j:ℝ)/135-θ).image Neg.neg) (-θ+D) hq h1 le_rfl (fun j hj => by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have h := mem_filter.mp hi
    have h' := hS i h.1
    have h₂ := h.2
    push_neg at h₂
    rw [abs_of_neg h₂] at h'; push_cast; linarith)
  rw [sum_image (by intro a _ b _ h; simpa using h)] at b
  have e₁ : ∀ j ∈ S.filter (fun j : ℤ => 0 ≤ (j:ℝ)/135-θ), 1/135*(exp (-|(j:ℝ)/135-θ|)*(P0+P1*|(j:ℝ)/135-θ|)) =
      exp (-D)*(1/135*(exp (-((j:ℝ)/135-(θ+D)))*((P0+P1*D)+P1*((j:ℝ)/135-(θ+D))+0*((j:ℝ)/135-(θ+D))^2))) := fun j hj => by
    rw [abs_of_nonneg (mem_filter.mp hj).2,key,show (j:ℝ)/135-θ-D = (j:ℝ)/135-(θ+D) by ring]
  have e₂ : ∀ j ∈ S.filter (fun j : ℤ => ¬0 ≤ (j:ℝ)/135-θ), 1/135*(exp (-|(j:ℝ)/135-θ|)*(P0+P1*|(j:ℝ)/135-θ|)) =
      exp (-D)*(1/135*(exp (-(((-j:ℤ):ℝ)/135-(-θ+D)))*((P0+P1*D)+P1*(((-j:ℤ):ℝ)/135-(-θ+D))+0*(((-j:ℤ):ℝ)/135-(-θ+D))^2))) := fun j hj => by
    have := (mem_filter.mp hj).2
    push_neg at this
    rw [abs_of_neg this,key,show -((j:ℝ)/135-θ)-D = ((-j:ℤ):ℝ)/135-(-θ+D) by push_cast; ring]
  have a' := mul_le_mul_of_nonneg_left a (exp_pos (-D)).le
  have b' := mul_le_mul_of_nonneg_left b (exp_pos (-D)).le
  rw [mul_sum] at a' b'
  rw [sum_congr rfl e₁,sum_congr rfl e₂]
  refine (add_le_add a' b').trans (le_of_eq (by ring))

/-! ### The series -/
noncomputable def eT (n : ℕ) (x : ℝ) : ℝ := ∑ m ∈ range n, x^m/m.factorial
theorem eT_err (n : ℕ) (x : ℝ) : |exp x-eT n x| ≤ |x|^n/n.factorial*exp |x| := by
  have h : ∀ y : ℝ, HasSum (fun m : ℕ => y^m/m.factorial) (exp y) := fun y => by
    have := NormedSpace.expSeries_div_hasSum_exp y
    rwa [←Real.exp_eq_exp_ℝ] at this
  have h₁ : HasSum (fun m : ℕ => x^(m+n)/(m+n).factorial) (exp x-eT n x) := (hasSum_nat_add_iff' n).mpr (h x)
  have h₂ : HasSum (fun m : ℕ => |x|^n/n.factorial*(|x|^m/m.factorial)) (|x|^n/n.factorial*exp |x|) := (h |x|).mul_left _
  rw [←h₁.tsum_eq,←Real.norm_eq_abs]
  refine tsum_of_norm_bounded h₂ fun m => ?_
  rw [Real.norm_eq_abs,abs_div,abs_pow,abs_of_nonneg (show (0:ℝ) ≤ ((m+n).factorial:ℝ) by positivity),pow_add]
  have hf : ((m.factorial:ℝ)*n.factorial) ≤ (m+n).factorial := by exact_mod_cast Nat.factorial_mul_factorial_dvd_factorial_add m n |> Nat.le_of_dvd (Nat.factorial_pos _)
  rw [show |x|^n/n.factorial*(|x|^m/m.factorial) = |x|^m*|x|^n/((m.factorial:ℝ)*n.factorial) by field_simp; (try ring)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf
end PanD.R
end
