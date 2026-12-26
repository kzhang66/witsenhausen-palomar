/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP51CellA
public import WitsBenchmark.CP51Narrow_T
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

-- V14NewGramBernsteinProduct 1ee295305a0cfb365d693d7e67f3f3deb3da47240e9fb85334414e9608eb979a
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
set_option Elab.async false
variable {n k : ℕ} {a b c d q u v x y z A B : ℝ}

theorem times_bound (h : |a-b| ≤ A) (he : |c| ≤ B) :
    |a*c-b*c| ≤ A*B := by rw [←sub_mul];exact mul_bound h he

theorem bound_times (he : |c| ≤ B) (h : |a-b| ≤ A) :
    |c*a-c*b| ≤ B*A := by rw [←mul_sub];exact mul_bound he h

theorem div_bound (h : |a| ≤ A) (hc : 0 < c) (hb : A ≤ B*c) :
    |a/c| ≤ B := by
  rw [abs_div,abs_of_pos hc]
  exact (div_le_iff₀ hc).mpr (h.trans hb)

theorem quot_bound (h : |a-b| ≤ A) (hc : 0 < c) (hb : A ≤ B*c) :
    |a/c-b/c| ≤ B := by rw [←sub_div];exact div_bound h hc hb

theorem binary_sum (h : |x| ≤ A) (he : |y| ≤ B) : |x+y| ≤ A+B :=
  (abs_add_le _ _).trans (add_le_add h he)

theorem unit_weight (n j : ℕ) : |weight n j| ≤ 1 := by
  unfold weight
  split <;> norm_num [abs_div]

theorem scale_weight (n j : ℕ) : |2 * weight n j| ≤ 2 := by
  rw [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  exact mul_le_of_le_one_right (by norm_num) (unit_weight n j)

/-- One product in a normalized sum. The real ordinate is used as
    stored, so only the table error and arithmetic enter here. -/
theorem product (hy : |y| ≤ 1e5) (ht : |q| ≤ 1) (hc : |c-q| ≤ 1e-30)
    (hp : Fl (y*c) u) (hw : |x| ≤ 1) (hv : Fl (u*x) v) :
    |v-y*q*x| ≤ 1.01e-25 := by
  have b : |c| ≤ 1.1 := (transport hc ht).trans (by norm_num)
  have e₁ := hp.err (mul_bound hy b)
  have be := (transport e₁ (mul_bound hy b))
  have e₂ := hv.err (mul_bound be hw)
  have e₃ := chain e₁ (bound_times hy hc)
  exact (chain e₂ (times_bound e₃ hw)).trans (by norm_num)

/-- The first three routines divide the endpoint factor before multiplying,
    and the wide routine divides after multiplication. -/
def Normalize (n : ℕ) (v c y : ℝ) :=
  (∃ u, Fl (c/n) u ∧ Fl (v*u) y) ∨ (∃ u, Fl (v*c) u ∧ Fl (u/n) y)

theorem normalize (hn : 70 ≤ n) (hv : |v| ≤ 3e7)
    (hc : |c| ≤ 2) (h : Normalize n v c y) :
    |y - v*c/n| ≤ 1e-27 := by
  have hl : (70:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : 0 < (n:ℝ) := by linarith only [hl]
  rcases h with ⟨u,h₁,h₂⟩|⟨u,h₁,h₂⟩
  · have ht : |c/n| ≤ 0.03 := div_bound hc h₀ (by linarith only [hl])
    have e := h₁.err ht
    have b := h₂.err (mul_bound hv (transport e ht))
    rw [mul_div_assoc]
    exact (chain b (bound_times hv e)).trans (by norm_num)
  have ht := mul_bound hv hc
  have e := h₁.err ht
  have hu : |u/n| ≤ 1e6 := div_bound (transport e ht) h₀ (by linarith only [hl])
  have g : |u/n-v*c/n| ≤ 1e-28 := quot_bound e h₀ (by linarith only [hl])
  exact (chain (h₂.err hu) g).trans (by norm_num)

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinTaylor da572d239ed6ab40140a80b833672dc8043948d4244b7db9741d74d867ba0a02
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
set_option Elab.async false
variable {n k : ℕ} {x : ℝ}

def term (n : ℕ) (x : ℝ) := x^n / (n.factorial:ℝ)

theorem term_step (n : ℕ) (x : ℝ) : term (n+1) x = term n x * x / (n+1:ℝ) := by
  have h : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [term,term,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

theorem diff_term (n : ℕ) (x : ℝ) : HasDerivAt (term (n+1)) (term n x) x := by
  have h : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  unfold term
  convert (hasDerivAt_pow (n+1) x).div_const (↑(n+1).factorial:ℝ) using 1
  rw [Nat.factorial_succ]
  simp only [Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_succ]
  field_simp

theorem majorant {g d : ℝ → ℝ} (h₀ : g 0 = 0) (hd : ∀ x, HasDerivAt g (d x) x)
    (hb : ∀ t, 0 ≤ t → d t ≤ term n t) (hx : 0 ≤ x) : g x ≤ term (n+1) x := by
  rcases hx.eq_or_lt with e|u
  · subst x; simp [h₀,term]
  have h (t : ℝ) := (diff_term n t).sub (hd t)
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope _ _ u
    (fun t _ => (h t).continuousAt.continuousWithinAt) (fun t _ => h t)
  have b := sub_nonneg.mpr (hb y hy.1.le)
  change term n y - d y = _ at he
  rw [he,sub_zero] at b
  have q := (le_div_iff₀ u).mp b
  rw [zero_mul] at q
  have h₁ : term (n+1) 0 = 0 := by simp [term]
  change 0 ≤ term (n+1) x - g x - (term (n+1) 0 - g 0) at q
  linarith only [q,h₀,h₁]

theorem abs_majorant {g d : ℝ → ℝ} (h₀ : g 0 = 0) (hd : ∀ x, HasDerivAt g (d x) x)
    (hb : ∀ t, 0 ≤ t → |d t| ≤ term n t) (hx : 0 ≤ x) : |g x| ≤ term (n+1) x := by
  refine abs_le.mpr ⟨?_,majorant h₀ hd (fun t ht => (abs_le.mp (hb t ht)).2) hx⟩
  have h := majorant (g:=fun t => -g t) (d:=fun t => -d t) (n:=n)
    (by simp [h₀]) (fun t => (hd t).neg)
    (fun t ht => neg_le.mp ((abs_le.mp (hb t ht)).1)) hx
  exact neg_le.mp h

def Csum (n : ℕ) (x : ℝ) := ∑ i ∈ range n, (-1:ℝ)^i * term (2*i) x
def Ssum (n : ℕ) (x : ℝ) := ∑ i ∈ range n, (-1:ℝ)^i * term (2*i+1) x

theorem sine_diff (n : ℕ) (x : ℝ) : HasDerivAt (Ssum n) (Csum n x) x := by
  exact HasDerivAt.fun_sum (u:=range n)
    (A:=fun i t => (-1:ℝ)^i * term (2*i+1) t)
    (fun i _ => (diff_term (2*i) x).const_mul _)

theorem cosine_diff (n : ℕ) (x : ℝ) : HasDerivAt (Csum (n+1)) (-Ssum n x) x := by
  have h : Csum (n+1) = fun t =>
      1 - ∑ i ∈ range n, (-1:ℝ)^i * term (2*i+1+1) t := by
    funext t
    rw [Csum,sum_range_succ']
    simp only [pow_succ,show ∀ i : ℕ, 2*(i+1)=2*i+1+1 by intro i;omega]
    simp [term,neg_mul,sum_neg_distrib,sub_eq_add_neg,add_comm]
  rw [h]
  exact (HasDerivAt.fun_sum (u:=range n)
    (A:=fun i t => (-1:ℝ)^i * term (2*i+1+1) t)
    (fun i _ => (diff_term (2*i+1) x).const_mul _)).const_sub _

theorem sine_remainder (hn : ∀ u, 0 ≤ u → |cos u - Csum n u| ≤ term (2*n) u)
    (hx : 0 ≤ x) : |sin x - Ssum n x| ≤ term (2*n+1) x := by
  refine abs_majorant (g:=fun t => sin t - Ssum n t) (d:=fun t => cos t - Csum n t)
    ?_ (fun t => (hasDerivAt_sin t).sub (sine_diff n t)) hn hx
  simp [Ssum,term]

theorem cosine_remainder (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    |cos x - Csum n x| ≤ term (2*n) x := by
  induction n generalizing x with
  | zero => simpa [Csum,term] using abs_cos_le_one x
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    refine abs_majorant (g:=fun t => cos t - Csum (n+1) t)
      (d:=fun t => -sin t - -Ssum n t) ?_
      (fun t => (hasDerivAt_cos t).sub (cosine_diff n t)) ?_ hx
    · try dsimp only
      rw [cos_zero,Csum,sum_range_succ']
      simp [term]
    intro t ht
    try dsimp only
    rw [neg_sub_neg,abs_sub_comm]
    exact sine_remainder ih ht

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinPi 3e93ab5f6fa22947f140425793afef91ce602ff9d8786347867f937f592d8f43
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option Elab.async false

def literal : ℝ := 3.141592653589793238462643383279502884

theorem literal_cos : |cos (literal/2)| ≤ 1e-34 := by
  have h₁ := cosine_remainder 18 (literal/2) (by norm_num [literal])
  have h₂ : term (2*18) (literal/2) ≤ 4e-35 := by norm_num [literal,term,Nat.factorial]
  have h₃ : |Csum 18 (literal/2)| ≤ 4e-35 := by
    rw [abs_le]
    norm_num [Csum,literal,term,Finset.sum_range_succ,Nat.factorial]
  exact (transport (h₁.trans h₂) h₃).trans (by norm_num)

theorem literal_pi : |literal-π| ≤ 4e-34 := by
  let t := literal/2-π/2
  have ht : |t| ≤ π/2 := by
    unfold t literal
    exact abs_le.mpr (by constructor <;> linarith only [pi_gt_three])
  have ha : |sin t| ≤ 1e-34 := by
    unfold t
    rw [sin_sub,cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,zero_sub,abs_neg]
    exact literal_cos
  have b := (Real.mul_abs_le_abs_sin ht).trans ha
  have e : literal-π = 2*t := by unfold t;ring
  rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [div_mul_eq_mul_div,div_le_iff₀ pi_pos] at b
  linarith only [b,pi_lt_four]

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinArgument 9a1c91aae14a459413fc77b12613d266c1431faa1084ae3e3c2cb300b1019928
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option Elab.async false
variable {n j : ℕ} {p u x t s : ℝ}

theorem stored_pi (hp : Fl literal p) : |p-π| ≤ 8e-34 := by
  have h := hp.err (show |literal| ≤ 3.2 by
    rw [abs_of_pos (by norm_num [literal] : 0 < literal)];norm_num [literal])
  exact (chain h literal_pi).trans (by norm_num)

theorem quotient (hn : 0 < n) (hj : j ≤ n) (hp : Fl literal p)
    (hu : Fl (p*j) u) (hx : Fl (u/n) x) :
    |x-node n j| ≤ 2e-33 := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : (0:ℝ) < n := by positivity
  have hj' : |(j:ℝ)| ≤ n := by rw [abs_of_nonneg (Nat.cast_nonneg _)];exact_mod_cast hj
  have p₁ : |π| ≤ 3.15 := by rw [abs_of_pos pi_pos];exact pi_lt_d2.le
  have p₂ : |p| ≤ 3.2 := (transport (stored_pi hp) p₁).trans (by norm_num)
  have e := hu.err (mul_bound p₂ hj')
  have v : |u/n| ≤ 3.3 :=
    div_bound (transport e (mul_bound p₂ hj')) h₂ (by linarith only [h₁])
  have d : |u/n-π*j/n| ≤ 1.3e-33 :=
    quot_bound (chain e (times_bound (stored_pi hp) hj')) h₂ (by linarith only [h₁])
  exact (chain (hx.err v) d).trans (by norm_num)

theorem folded_le (n i : ℕ) : folded n i ≤ n := by unfold folded;omega

theorem square_input (ht : t ∈ Icc (0:ℝ) π) (hx : |x-t| ≤ 2e-33) (hs : Fl (x*x) s) :
    |s-t^2| ≤ 2e-32 ∧ |s| ≤ 10 := by
  have h₀ : |t| ≤ 3.15 := by rw [abs_of_nonneg ht.1];exact ht.2.trans pi_lt_d2.le
  have h₁ : |x| ≤ 3.16 := (transport hx h₀).trans (by norm_num)
  have h₂ := hs.err (mul_bound h₁ h₁)
  have h₃ := mul_bound hx (binary_sum h₁ h₀)
  rw [show (x-t)*(x+t)=x*x-t^2 by ring] at h₃
  exact ⟨(chain h₂ h₃).trans (by norm_num),(transport h₂ (mul_bound h₁ h₁)).trans (by norm_num)⟩

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinAbsolute 8e0ef319dc4e64ef6ff608cbe1384449f38569fba6a733e80061fd6754f1451e
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option Elab.async false
variable {k : ℕ} {t : ℝ}

def factor (k : ℕ) := (2*(k:ℝ)+1)*(2*(k:ℝ)+2)
theorem factor_pos (k : ℕ) : 0 < factor k := by unfold factor;positivity

theorem pair (k : ℕ) (t : ℝ) :
    term (2*(k+1)) t = term (2*k) t * t^2 / factor k := by
  rw [show 2*(k+1)=2*k+1+1 by omega,term_step,term_step,factor]
  push_cast
  rw [show (2:ℝ)*k+1+1 = 2*k+2 by ring]
  field_simp

theorem term_nonneg (k : ℕ) (t : ℝ) : 0 ≤ term (2*k) t := by
  rw [term,pow_mul]
  positivity

theorem even_bound (h : t^2 ≤ 10) (k : ℕ) : term (2*k) t ≤ 10^k / (↑(2*k).factorial:ℝ) := by
  rw [term,pow_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h _) (by positivity)

theorem ratio (h : t^2 ≤ 10) (hk : 3 ≤ k) :
    term (2*(k+1)) t ≤ term (2*k) t / 5 := by
  have hs : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hb : 50 ≤ factor k := by unfold factor;nlinarith only [hs]
  rw [pair,div_le_iff₀ (factor_pos k)]
  linarith only [mul_le_mul_of_nonneg_left h (term_nonneg k t),
    mul_le_mul_of_nonneg_left hb (term_nonneg k t)]

theorem tail (h : t^2 ≤ 10) (k : ℕ) (hk : 3 ≤ k) :
    (∑ j ∈ range k, term (2*j) t) + 1.25*term (2*k) t < 12 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have a := even_bound h 0
    have b := even_bound h 1
    have c := even_bound h 2
    have d := even_bound h 3
    norm_num [Nat.factorial,sum_range_succ] at a b c d ⊢
    linarith only [a,b,c,d]
  | succ k hk ih =>
    rw [sum_range_succ]
    linarith only [ih,ratio h hk]

theorem absolute (h : t^2 ≤ 10) (k : ℕ) (hk : 3 ≤ k) :
    (∑ j ∈ range k, term (2*j) t) < 12 := by
  linarith only [tail h k hk,term_nonneg k t]

theorem tail_cost (ht : 0 ≤ t) (h : t^2 ≤ 10) : |cos t-Csum 31 t| ≤ 1e-54 := by
  exact ((cosine_remainder 31 t ht).trans (even_bound h 31)).trans (by norm_num [Nat.factorial])

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinHorner ff779db7391a82c30297883d138bdf0d70cf6a8cd995c22d377b340d84db4139
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000
set_option Elab.async false
variable {k n : ℕ} {x t y v : ℝ} {s : ℕ → ℝ}

/-- A single iteration of cq, with i=k+1. Each arithmetic operation is
    rounded separately as in the non-contracting evaluation. -/
def Step (x : ℝ) (k : ℕ) (v y : ℝ) :=
  ∃ a b c, Fl (x*x) a ∧ Fl (v*a) b ∧ Fl (b/factor k) c ∧ Fl (1-c) y

theorem step_error (h : Step x k v y) (ht : t ∈ Icc (0:ℝ) π) (hx : |x-t| ≤ 2e-33)
    (hv : |v| ≤ 3) : |y - (1-v*t^2/factor k)| ≤ 4e-32 := by
  have hl : 2 ≤ factor k := by
    unfold factor
    nlinarith only [Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨a,b,c,ha,hb,hc,hy⟩ := h
  obtain ⟨e₁,b₁⟩ := square_input ht hx ha
  have u := mul_bound hv b₁
  have e₂ := hb.err u
  have e₃ : |b/factor k-v*t^2/factor k| ≤ 3.2e-32 :=
    quot_bound (chain e₂ (bound_times hv e₁)) (factor_pos k) (by linarith only [hl])
  have b₂ : |b/factor k| ≤ 16 := div_bound (transport e₂ u) (factor_pos k)
    (by linarith only [hl])
  have e₄ := hc.err b₂
  have b₃ : |1-c| ≤ 18 := (abs_sub _ _).trans
    ((add_le_add (show |(1:ℝ)| ≤ 1 by norm_num) (transport e₄ b₂)).trans (by norm_num))
  have e₅ := chain e₄ e₃
  have f : |(1-c) - (1-v*t^2/factor k)| ≤ 1e-34*16+1e-40+3.2e-32 := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact e₅
  exact (chain (hy.err b₃) f).trans (by norm_num)

theorem ten (ht : t ∈ Icc (0:ℝ) π) : t^2 ≤ 10 :=
  (pow_le_pow_left₀ ht.1 (ht.2.trans pi_lt_d2.le) 2).trans (by norm_num)

theorem horner_bound (ht : t ∈ Icc (0:ℝ) π) (hx : |x-t| ≤ 2e-33)
    (h₀ : s 30 = 1) (hs : ∀ k < 30, Step x k (s (k+1)) (s k)) :
    ∀ k, k ≤ 30 → 1 ≤ k → |s k| ≤ 3 := by
  have l (i : ℕ) (hi : i < 30) (hb : |s (i+1)| ≤ 2) :
      |s i| ≤ 4e-32+(1+20/factor i) := by
    have h₁ := step_error (hs i hi) ht hx (hb.trans (by norm_num))
    apply transport h₁
    apply (abs_sub _ _).trans
    rw [abs_one,abs_div,abs_of_pos (factor_pos i),abs_mul,abs_of_nonneg (sq_nonneg t)]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      ((mul_le_mul hb (ten ht) (sq_nonneg _) (by norm_num)).trans (by norm_num)) (factor_pos i).le)
  have e (i : ℕ) (hi : i ≤ 30) (hp : 2 ≤ i) : |s i| ≤ 2 := by
    induction hi using Nat.decreasingInduction with
    | self => rw [h₀,abs_one];norm_num
    | of_succ i hi ih =>
      have h : (2:ℝ) ≤ i := by exact_mod_cast hp
      have h₁ : 30 ≤ factor i := by unfold factor;nlinarith only [h]
      have h₂ : 20/factor i ≤ 0.7 := (div_le_iff₀ (factor_pos i)).mpr (by linarith only [h₁])
      exact (l i hi (ih (by omega))).trans (by linarith only [h₂])
  intro k hk hp
  rcases hp.eq_or_lt with h|h
  · subst k
    exact (l 1 (by decide) (e 2 (by decide) le_rfl)).trans (by norm_num [factor])
  exact (e k hk h).trans (by norm_num)

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinTransform 81abac3848ef7b73cb06271e8782e1b73182181f6ac6e6de603b32e67d8cbc3b
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
set_option Elab.async false
variable {n k : ℕ} {a C : ℕ → ℝ} {z : ℝ}

def exactTerm (n k : ℕ) (a : ℕ → ℝ) (j : ℕ) :=
  a j*cos (k*node n j)*weight n j

def Dot (n k : ℕ) (C a : ℕ → ℝ) (z : ℝ) :=
  ∃ p : ℕ → ℝ, (∀ j ≤ n, ∃ u, Fl (a j*C (k*j % (2*n))) u ∧ Fl (u*weight n j) (p j)) ∧
  ∃ v, SumTrace (n+1) 0 p v ∧ Normalize n v (2*weight n k) z

theorem scale (n k : ℕ) (a : ℕ → ℝ) :
    coeff n a k = (∑ j ∈ range (n+1), exactTerm n k a j)*(2*weight n k)/n := by
  rw [div_eq_mul_inv,sum_mul,sum_mul,coeff]
  exact sum_congr rfl (fun j _ => by unfold exactTerm;ring)

theorem linear (hn : 70 ≤ n) (hu : n ≤ 240) (hc : Table n C)
    (ha : ∀ j ≤ n, |a j| ≤ 1e5) (hs : Dot n k C a z) :
    |z-coeff n a k| ≤ 3e-25 ∧ |z| ≤ 3e5 := by
  have hn' : (70:ℝ) ≤ n := by exact_mod_cast hn
  have hu' : (n:ℝ) ≤ 240 := by exact_mod_cast hu
  have h₀ : 0 < (n:ℝ) := by linarith only [hn']
  obtain ⟨p,hp,v,hv,hz⟩ := hs
  have h₁ (j : ℕ) (hj : j < n+1) : |exactTerm n k a j| ≤ 1e5 :=
    (mul_bound (mul_bound (ha j (by omega)) (abs_cos_le_one _)) (unit_weight n j)).trans
      (by norm_num)
  have h₂ (j : ℕ) (hj : j < n+1) : |p j-exactTerm n k a j| ≤ 1.01e-25 := by
    obtain ⟨u,he,hb⟩ := hp j (by omega)
    exact product (ha j (by omega)) (abs_cos_le_one _)
      (hc.read (by omega) k j) he (unit_weight n j) hb
  have h₃ := accumulate (Y:=0) (B:=1.1e-25) (x:=3e7) hv h₁ h₂ (by norm_num)
    (by push_cast;linarith only [hu']) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [zero_add,Nat.cast_succ] at h₃
  have h₄ : |∑ j ∈ range (n+1), exactTerm n k a j| ≤ (n+1:ℝ)*1e5 := by
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (fun j hj => h₁ j (mem_range.mp hj))).trans ?_)
    simp [nsmul_eq_mul]
  have h₅ : |v| ≤ 3e7 := (transport h₃ h₄).trans (by linarith only [hu'])
  have h₆ := normalize hn h₅ (scale_weight n k) hz
  have d := times_bound h₃ (scale_weight n k)
  have e := quot_bound d h₀ (B:=2.9e-25) (by linarith only [hn'])
  have r : |z-coeff n a k| ≤ 3e-25 := by
    rw [scale]
    exact (chain h₆ e).trans (by norm_num)
  have b : |coeff n a k| ≤ 2.1e5 := by
    rw [scale]
    exact div_bound (mul_bound h₄ (scale_weight n k)) h₀ (by linarith only [hn'])
  exact ⟨r,(transport r b).trans (by norm_num)⟩

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinScale 3f30f03fb9aa490c25d08f7b2c520a8b5bb774dfa8cdf74503e283b73e980ee1
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
set_option Elab.async false
variable {k : ℕ} {y z h A B : ℝ}

/-- A = 28, 1, 10 or 250. The final divisor equals 1 in both thirteen-cell
    routines. Identity multiplications and divisions are allowed exactly. -/
structure Width (h A B : ℝ) : Prop where
  pos : 0 < h
  scale : |A| ≤ 250
  denom : 0.04 ≤ B
  accurate : |B-A*h| ≤ 1e-33

def Price (k : ℕ) (A B z y : ℝ) :=
  ∃ u v w, Fl (|z| *k) u ∧ Fl (u*k) v ∧ Fl (v*A) w ∧ Fl (w/B) y

theorem square {u v : ℝ} (hk : k ≤ 240) (hz : |z| ≤ 3e5)
    (hu : Fl (|z| *k) u) (hv : Fl (u*k) v) :
    |v - |z| *(k:ℝ)^2| ≤ 4e-24 ∧ |v| ≤ 1.8e10 := by
  have h : |(k:ℝ)| ≤ 240 := by rw [abs_of_nonneg (Nat.cast_nonneg _)];exact_mod_cast hk
  have m : abs |z| ≤ 3e5 := by rwa [abs_abs]
  have e₁ := hu.err (mul_bound m h)
  have b := mul_bound (transport e₁ (mul_bound m h)) h
  have e₂ := hv.err b
  rw [sq,←mul_assoc]
  exact ⟨(chain e₂ (times_bound e₁ h)).trans (by norm_num),
    (transport e₂ b).trans (by norm_num)⟩

theorem price (hk : k ≤ 240) (hz : |z| ≤ 3e5)
    (hw : Width h A B) (hb : (k:ℝ)^2 / h ≤ 1.25e6)
    (hp : Price k A B z y) :
    |y - |z| *(k:ℝ)^2 / h| ≤ 7e-20 := by
  obtain ⟨u,v,w,hu,hv,h₁,h₂⟩ := hp
  obtain ⟨e₀,ev⟩ := square hk hz hu hv
  have eb := mul_bound ev hw.scale
  have ew := h₁.err eb
  have eq := chain ew (times_bound e₀ hw.scale)
  let q := |z| *(k:ℝ)^2 / h
  have ec : |q| ≤ 4e11 := by
    have ht := hw.pos
    unfold q
    rw [abs_of_nonneg (by positivity),mul_div_assoc]
    exact (mul_le_mul hz hb (by positivity) (by norm_num)).trans (by norm_num)
  have ed := bound_times ec hw.accurate
  have e : q*(A*h)=|z| *(k:ℝ)^2*A := by
    have h₀ := hw.pos
    unfold q
    field_simp
  rw [e,abs_sub_comm] at ed
  have bp : 0 < B := by linarith only [hw.denom]
  have ep : |w/B-(q*B)/B| ≤ 6e-20 :=
    quot_bound (chain eq ed) bp (by linarith only [hw.denom])
  rw [mul_div_cancel_right₀ _ bp.ne'] at ep
  exact (chain (h₂.err (transport ep ec)) ep).trans (by norm_num)

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinSum 1a76e5b31e1c16c7624274433aaca99f60df6f3d2cb23199e12178f54a1ed0dc
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option Elab.async false
variable {n m k : ℕ} {A B h Y y : ℝ} {C a z : ℕ → ℝ}

def totalPrice (m : ℕ) (h : ℝ) (z : ℕ → ℝ) :=
  ∑ k ∈ range (m+1), |z k| *(k:ℝ)^2/h

def Report (m : ℕ) (A B : ℝ) (z : ℕ → ℝ) (Y : ℝ) :=
  ∃ p : ℕ → ℝ, (∀ k ≤ m, Price k A B (z k) (p k)) ∧ SumTrace (m+1) 0 p Y

theorem report_error (hm : m ≤ 240) (hw : Width h A B)
    (hc : (m:ℝ)^2/h ≤ 1.25e6) (hz : ∀ k ≤ m, |z k| ≤ 3e5)
    (hr : Report m A B z Y) : |Y-totalPrice m h z| ≤ (m+1:ℝ)*1e-19 := by
  have hr' := hw.pos
  have hm' : (m:ℝ) ≤ 240 := by exact_mod_cast hm
  obtain ⟨p,hp,hs⟩ := hr
  have g (i : ℕ) (hi : i < m+1) : (i:ℝ)^2/h ≤ 1.25e6 :=
    (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show i≤m by omega)) 2)
       hr'.le).trans hc
  let v (i : ℕ) := |z i| *(i:ℝ)^2 / h
  have e (i : ℕ) (hi : i < m+1) : |v i| ≤ 4e11 := by
    unfold v
    rw [abs_of_nonneg (by positivity), mul_div_assoc]
    exact (mul_le_mul (hz i (by omega)) (g i hi) (by positivity) (by norm_num)).trans
      (by norm_num)
  have b (i : ℕ) (hi : i < m+1) : |p i - v i| ≤ 7e-20 :=
    price (by omega) (hz i (by omega)) hw (g i hi) (hp i (by omega))
  have u := accumulate (x:=1e14) (Y:=0) (B:=1e-19) hs e b (by norm_num)
    (by push_cast;linarith only [hm']) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [zero_add,Nat.cast_succ] at u

theorem coefficient_error (hn : 70 ≤ n) (hu : n ≤ 240) (hc : Table n C)
    (ha : ∀ j ≤ n, |a j| ≤ 1e5) (hd : ∀ k ≤ m, Dot n k C a (z k))
    (hp : 0 < h) :
    |totalPrice m h z - totalPrice m h (coeff n a)| ≤
      (m+1:ℝ) * (3e-25*((m:ℝ)^2/h)) := by
  rw [totalPrice,totalPrice,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have b (i : ℕ) (hi : i ∈ range (m+1)) :
      abs (|z i| *(i:ℝ)^2/h - |coeff n a i| *(i:ℝ)^2/h) ≤ 3e-25*((m:ℝ)^2/h) := by
    have hl : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
    have e := abs_perturb (linear hn hu hc ha (hd i hl)).1
    have g : abs ((i:ℝ)^2/h) ≤ (m:ℝ)^2/h := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hl) 2) hp.le
    rw [mul_div_assoc,mul_div_assoc]
    exact times_bound e g
  exact (sum_le_sum b).trans (le_of_eq (by simp [nsmul_eq_mul]))

structure Budget (n : ℕ) (h : ℝ) : Prop where
  low : 70 ≤ n
  high : n ≤ 240
  slope : (n:ℝ)^2/h ≤ 1.25e6
  error : (n+1:ℝ)*1e-19+(n+1:ℝ)*(3e-25*((n:ℝ)^2/h)) < 1e-16

theorem four_budgets :
    Budget 110 (0.625*3.29462462351828166/28) ∧ Budget 110 0.04375 ∧
    Budget 240 0.10 ∧ Budget 70 0.004 := by
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;> norm_num

theorem weighted_error (hn : Budget n h) (hw : Width h A B) (hc : Table n C)
    (ha : ∀ j ≤ n, |a j| ≤ 1e5) (hd : ∀ k ≤ n, Dot n k C a (z k))
    (hr : Report n A B z Y) : |Y-weighted n h a| < 1e-16 := by
  have r := report_error hn.high hw hn.slope
    (fun i hi => (linear hn.low hn.high hc ha (hd i hi)).2) hr
  have e := coefficient_error hn.low hn.high hc ha hd hw.pos
  exact (chain r e).trans_lt hn.error

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinCosine 6cf44c7d23b5214cb3d36f5a5974638ad0f4810edb08005b318bc497e8aca7d3
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option Elab.async false
variable {k n : ℕ} {x t y : ℝ} {s C a z : ℕ → ℝ}

def approxAt (s : ℕ → ℝ) (t : ℝ) (k : ℕ) :=
  Csum k t + (-1:ℝ)^k * term (2*k) t * s k

theorem advance (s : ℕ → ℝ) (t : ℝ) (k : ℕ) :
    approxAt s t k - approxAt s t (k+1) =
      (-1:ℝ)^k * term (2*k) t * (s k-(1-s (k+1)*t^2/factor k)) := by
  rw [approxAt,approxAt,pair,pow_succ,Csum,Csum,sum_range_succ]
  ring

theorem propagation (ht : t ∈ Icc (0:ℝ) π) (hx : |x-t| ≤ 2e-33)
    (h₀ : s 30 = 1) (hs : ∀ k < 30, Step x k (s (k+1)) (s k))
    (k : ℕ) (hk : k ≤ 30) :
    |s 0 - approxAt s t k| ≤ (∑ j ∈ range k, term (2*j) t)*4e-32 := by
  induction k with
  | zero => simp [approxAt,Csum,term]
  | succ k ih =>
    have h : |approxAt s t k - approxAt s t (k+1)| ≤ term (2*k) t * 4e-32 := by
      rw [advance,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
        abs_of_nonneg (term_nonneg k t)]
      exact mul_le_mul_of_nonneg_left
        (step_error (hs k hk) ht hx (horner_bound ht hx h₀ hs _ hk (by omega)))
        (term_nonneg k t)
    rw [sum_range_succ,add_mul]
    exact chain (ih (by omega)) h

def Cq (x y : ℝ) :=
  ∃ s : ℕ → ℝ, s 30 = 1 ∧ s 0 = y ∧ ∀ k < 30, Step x k (s (k+1)) (s k)

theorem cosine_error (ht : t ∈ Icc (0:ℝ) π) (hx : |x-t| ≤ 2e-33) (hs : Cq x y) :
    |y - cos t| < 1e-30 := by
  obtain ⟨s,h₀,rfl,hr⟩ := hs
  have u := propagation ht hx h₀ hr 30 le_rfl
  have e : approxAt s t 30 = Csum 31 t := by
    rw [approxAt,h₀,mul_one,Csum,Csum,sum_range_succ (n:=30)]
  rw [e] at u
  have v := tail_cost ht.1 (ten ht)
  rw [abs_sub_comm] at v
  exact (chain u v).trans_lt (by linarith only [absolute (ten ht) 30 (by decide)])

def TableTrace (n : ℕ) (C : ℕ → ℝ) :=
  ∃ p, Fl literal p ∧ ∀ i < 2*n, ∃ u x,
    Fl (p*folded n i) u ∧ Fl (u/n) x ∧ Cq x (C i)

theorem table (hn : 0 < n) (h : TableTrace n C) : Table n C := by
  obtain ⟨p,hp,hc⟩ := h
  intro i hi
  obtain ⟨u,x,hu,hx,hs⟩ := hc i hi
  have he := folded_le n i
  exact (cosine_error (node_angle hn he) (quotient hn he hp hu hx) hs).le

theorem cosine_sums {A B h Y : ℝ}
    (hn : Budget n h) (hw : Width h A B) (hc : TableTrace n C)
    (ha : ∀ j ≤ n, |a j| ≤ 1e5) (hd : ∀ k ≤ n, Dot n k C a (z k))
    (hr : Report n A B z Y) : |Y-weighted n h a| < 1e-16 :=
  weighted_error hn hw (table (lt_of_lt_of_le (by decide) hn.low) hc) ha hd hr

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinApprox 2216d956f844af56d5d504c6b83673b2438aa527e33d22b9bbfa9c9f6c7195b8
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein
set_option maxHeartbeats 350000
set_option maxRecDepth 6000
set_option Elab.async false
variable {n m : ℕ} {M r c h x t : ℝ} {a b : ℕ → ℝ} {f : ℝ → ℝ}

/-- The first n+1 actual coefficients of the analytic continuation, in
    the original (unscaled) phase coordinate. -/
theorem truncate (n : ℕ) (hh : 0<h) (hp : 0 ≤ M) (hr : 1<r)
    (he : Expansion M r (fun u => f (c+h*cos u))) :
    ∃ a : ℕ → ℝ,
      (∀ t ∈ Icc (0:ℝ) π,
       |f (c+h*cos t) - panel n a c h (c+h*cos t)| ≤ valueTail M r n) ∧
      (∀ x ∈ Icc (c-h) (c+h), ∀ d : ℝ, HasDerivAt f d x →
        |d-deriv (panel n a c h) x| ≤ diffTail M r n h) := by
  obtain ⟨a,ha,hs⟩ := he
  refine ⟨a,fun t ht => ?_,fun x hx d hd => ?_⟩
  · rw [panel_at n a c hh]
    exact prefix_value (f:=fun v => f (c+h*cos v)) (t:=t) n hp hr ha (hs t ht)
  refine derivative_from_variation (by linarith only [hh]) hx
    (hd.fun_sub ((panel_diff n a c h x).hasDerivAt)) ?_
  intro y hy
  obtain ⟨u,hu,rfl⟩ := chart hh hx
  obtain ⟨v,hv,rfl⟩ := chart hh hy
  rw [panel_at n a c hh,panel_at n a c hh,add_sub_add_left_eq_sub,←mul_sub,abs_mul,abs_of_pos hh]
  exact prefix_variation (f:=fun v => f (c+h*cos v)) (t:=v) (u:=u) n hp hr hh ha (hs v hv) (hs u hu)

/-- Subtract the low-degree approximant without extending its degree. -/
theorem panel_gap (hm : m ≤ n) (hh : 0 < h) (a b : ℕ → ℝ) (c : ℝ) :
    Cosine n (fun t => (panel n a c h - panel m b c h) (c+h*cos t)) := by
  refine ⟨fun k => a k - if k < m+1 then b k else 0,fun t => ?_⟩
  simp only [Pi.sub_apply,panel_at _ _ _ hh,prefixSum,sub_mul,sum_sub_distrib,mode]
  congr 1
  trans ∑ k ∈ range (m+1), (if k < m+1 then b k else 0)*cos (k*t)
  · exact sum_congr rfl (fun k hk => by rw [if_pos (mem_range.mp hk)])
  exact sum_subset (range_mono (Nat.succ_le_succ hm)) (fun i _ hi => by
    rw [if_neg (fun h => hi (mem_range.mpr h)),zero_mul])

end Wits.Gaussian.V14.Interpolation.Bernstein

end
end

-- V14NewGramErrors 3c73d1bb6302f55426b7133b6d05bf3cd64b167dd97b1056052cbfe8e4011489
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {θ w : ℝ} {f g : ℝ → ℝ}

/-- Separate nodal computation, error of a norm, and analytic interpolation. -/
structure Measurements (n : ℕ) (r θ w : ℝ) (f g : ℝ → ℝ) (v ε z : ℝ) : Prop where
  nodes : ∀ j : ℕ, j ≤ n → ∃ y : ℝ, y^2 ≤ v ∧ |g (node n j)-y| ≤ ε
  squares : ∀ j : ℕ, j ≤ n → f (node n j) = g (node n j)^2
  error : |f θ - interp n f θ| ≤ valueTail 1e15 r n
  omitted : |w^2 - f θ| ≤ z

theorem first_eta (ht : θ ∈ Icc (0:ℝ) π)
    (h : Measurements 110 2.4 θ w f g 1e-26 3e-13 1e-30) : |w| < 1e-12 := by
  exact squared_transfer (b:=1e-13) (norm110 ht) (by norm_num) h.nodes (by norm_num)
    h.squares (h.error.trans remainder15_110.le) h.omitted (by norm_num) (by norm_num)

theorem first_zeta (ht : θ ∈ Icc (0:ℝ) π)
    (h : Measurements 110 2.4 θ w f g 1e-23 1.1e-12 1e-30) : |w| < 1e-11 := by
  exact squared_transfer (b:=3.2e-12) (norm110 ht) (by norm_num) h.nodes (by norm_num)
    h.squares (h.error.trans remainder15_110.le) h.omitted (by norm_num) (by norm_num)

theorem continued_eta (ht : θ ∈ Icc (0:ℝ) π)
    (h : Measurements 110 2.4 θ w f g 1e-24 3e-13 1e-30) : |w| < 3e-12 := by
  exact squared_transfer (b:=1e-12) (norm110 ht) (by norm_num) h.nodes (by norm_num)
    h.squares (h.error.trans remainder15_110.le) h.omitted (by norm_num) (by norm_num)

theorem continued_zeta (ht : θ ∈ Icc (0:ℝ) π)
    (h : Measurements 110 2.4 θ w f g 5e-26 1.1e-12 1e-30) : |w| < 3e-12 := by
  exact squared_transfer (b:=2.24e-13) (norm110 ht) (by norm_num) h.nodes (by norm_num)
    h.squares (h.error.trans remainder15_110.le) h.omitted (by norm_num) (by norm_num)

theorem wide_eta (ht : θ ∈ Icc (0:ℝ) π)
    (h : Measurements 240 1.9 θ w f g 4e-30 3e-13 1e-30) : |w| < 3e-12 := by
  exact squared_transfer (b:=2e-15) (norm240 ht) (by norm_num) h.nodes (by norm_num)
    h.squares (h.error.trans remainder15_240.le) h.omitted (by norm_num) (by norm_num)

theorem wide_zeta (ht : θ ∈ Icc (0:ℝ) π)
    (h : Measurements 240 1.9 θ w f g 2e-31 1.1e-12 1e-30) : |w| < 3e-12 := by
  exact squared_transfer (b:=4.5e-16) (norm240 ht) (by norm_num) h.nodes (by norm_num)
    h.squares (h.error.trans remainder15_240.le) h.omitted (by norm_num) (by norm_num)

/-- On the local panel the quoted node error is an error of the square. -/
theorem local_squares {v : ℝ} (ht : θ ∈ Icc (0:ℝ) π) (hv : v ≤ 3e-30)
    (hm : ∀ j : ℕ, j ≤ 70 → ∃ y : ℝ, y^2 ≤ v ∧ |f (node 70 j) - y^2| ≤ 3e-33)
    (ha : |f θ-interp 70 f θ| ≤ valueTail 1e15 5 70) (hz : |w^2 - f θ| ≤ 1e-33) :
    |w| < 1e-14 := by
  have h (j : ℕ) (hj : j ≤ 70) : |f (node 70 j)| ≤ 3e-30+3e-33 := by
    obtain ⟨y,hy,he⟩ := hm j hj
    obtain ⟨l,u⟩ := abs_le.mp he
    apply abs_le.mpr
    constructor <;> linarith only [l,u,hy,hv,sq_nonneg y]
  have e := transfer (norm70 ht) (by norm_num) h (ha.trans remainder15_70.le) hz
  rw [abs_of_nonneg (sq_nonneg _)] at e
  nlinarith only [e,sq_abs w]

theorem derivative_costs :
    3e-9+4.1*1.3e-12*110/(0.6*(0.625*3.29462462351828166/28))+1e-19+1e-16 < (1.7e-8:ℝ) ∧
    1e-9+4.1*1.3e-12*110/(0.6*0.04375)+1e-19+1e-16 < (2.8e-8:ℝ) ∧
    2.7e-9+1.55*2.11e-12*128/0.08+1e-13+1e-16 < (9e-9:ℝ) ∧
    1e-10+4*1e-18*70^2/0.004+1e-19+1e-16 < (2e-10:ℝ) := by norm_num
end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramBernsteinWide 552f8db221f46710d7cf8121be22297831b4815f9ac285c006240767e0a62fae
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
set_option Elab.async false
variable {c x : ℝ} {a b : ℕ → ℝ} {f : ℝ → ℝ}

/-- The 241 measurements, their arithmetic allowances and the first
    eleven coefficients of the computed polynomial. -/
structure WideInput (c : ℝ) (f : ℝ → ℝ) (b y : ℕ → ℝ) : Prop where
  series : Expansion 1e15 1.9 (fun t => f (c+0.10*cos t))
  weighted : (∑ k ∈ range (10+1), |b k| * (k:ℝ)^2 / 0.10) ≤ 2.7e-9 + 1e-16
  measured : ∀ j : ℕ, j ≤ 240 →
    |f (c+0.10*cos (node 240 j)) - y j| ≤ 2.1e-12 + 1e-18
  residual : ∀ j : ℕ, j ≤ 240 →
    |y j - panel 10 b c 0.10 (c+0.10*cos (node 240 j))| ≤ 1e-18 + 1e-16

theorem force_gap (a b : ℕ → ℝ) (hx : |x-c| ≤ 0.06)
    (hs : ∀ j : ℕ, j ≤ 240 →
     |(panel 128 a c 0.10 - panel 10 b c 0.10) (c+0.10*cos (node 240 j))| ≤ 2.11e-12) :
    |deriv (panel 128 a c 0.10) x - deriv (panel 10 b c 0.10) x| ≤
      1.55 * 2.11e-12 * 128 / 0.08 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hg : x ∈ Icc (c-0.10) (c+0.10) := by constructor <;> linarith only [hl,hu]
  obtain ⟨t,_,rfl⟩ := chart (by norm_num) hg
  have ht : |cos t| ≤ 0.6 := abs_le.mpr (by constructor <;> linarith only [hl,hu])
  refine wide (panel_gap (by decide : 10 ≤ 128) (by norm_num) a b c) hs ht ?_
  have hd := ((panel_diff 128 a c 0.10 (c+0.10*cos t)).hasDerivAt).sub
    ((panel_diff 10 b c 0.10 (c+0.10*cos t)).hasDerivAt)
  have h : HasDerivAt (fun s => c + 0.10 * cos s) (-0.10 * sin t) t := by
    convert ((hasDerivAt_cos t).const_mul 0.10).const_add c using 1
    ring
  exact (hd.comp t h).deriv

theorem wide_force {y : ℕ → ℝ} (hi : WideInput c f b y)
    (hx : |x-c| ≤ 0.06) {d d₀ : ℝ} (hd : HasDerivAt f d x)
    (htail : |d₀-d| ≤ 1e-30) :
    |d₀| < 9e-9 := by
  obtain ⟨a,hs,ha⟩ := truncate (f:=f) (c:=c) (M:=1e15) (r:=1.9) (h:=0.10) 128 (by norm_num) (by norm_num) (by norm_num) hi.series
  have h (j : ℕ) (hj : j ≤ 240) :
      |(panel 128 a c 0.10 - panel 10 b c 0.10) (c+0.10*cos (node 240 j))| ≤ 2.11e-12 := by
    have h₁ := (hs _ (node_angle (by decide) hj)).trans remainder15_128.le
    have h₂ := hi.measured j hj
    have h₃ := hi.residual j hj
    rw [Pi.sub_apply]
    exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
      (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2])
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hg : x ∈ Icc (c-0.10) (c+0.10) := by constructor <;> linarith only [hl,hu]
  have h₁ := (ha _ hg _ hd).trans diff128.le
  have h₂ := force_gap a b hx h
  have h₃ := (panel_deriv 10 b (by norm_num) hg).trans hi.weighted
  apply abs_lt.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2,(abs_le.mp htail).1,(abs_le.mp htail).2]

end Wits.Gaussian.V14.Interpolation.Bernstein

end
end

-- V14NewGramBernsteinBoth 01a5600464f3fe1bfb31699df16586b4f75c03ad5aa955fda1745331056f8178
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option Elab.async false
variable {c d x : ℝ} {F : ℂ → ℂ} {J : ℝ → ℝ}

def read (c : ℝ) (F : ℂ → ℂ) (x : ℝ) := (F (((x-c)/0.10 : ℝ) : ℂ)).re

theorem read_at (c : ℝ) (F : ℂ → ℂ) (t : ℝ) :
    read c F (c+0.10*cos t) = (F (cos t)).re := by
  rw [read,show (c+0.10*cos t-c)/0.10 = cos t by field_simp; ring]

theorem read_smooth (he : Ellipse 1e15 1.9 F) (hx : |x-c| ≤ 0.06) :
    DifferentiableAt ℝ (read c F) x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hg : x ∈ Icc (c-0.10) (c+0.10) := by constructor <;> linarith only [hl,hu]
  let t := arccos ((x-c)/0.10)
  have hn : ‖circleMap 0 1 t‖ ∈ Icc (1:ℝ) 1.9 := by
    rw [norm_circleMap_zero]
    norm_num
  have hd := he.regular _ hn
  rw [jouk_angle,show cos t = (x-c)/0.10 from to_phase (by norm_num) hg] at hd
  exact (hd.hasDerivAt.real_of_complex.comp x
    (((hasDerivAt_id' x).sub_const c).div_const 0.10)).differentiableAt

/-- Input data for one panel. The final line concerns only the omitted
    portion of the integral, and the analytic continuation is required
    only over the parameter-1.9 ellipse. -/
structure WideMeasurements (d c : ℝ) (J : ℝ → ℝ) (F : ℂ → ℂ) (b y : ℕ → ℝ) : Prop where
  holomorphic : Ellipse 1e15 1.9 F
  weighted : (∑ k ∈ range (10+1), |b k| * (k:ℝ)^2 / 0.10) ≤ 2.7e-9 + 1e-16
  measured : ∀ j : ℕ, j ≤ 240 → |(F (cos (node 240 j))).re - y j| ≤ 2.1e-12 + 1e-18
  residual : ∀ j : ℕ, j ≤ 240 →
    |y j - prefixSum 10 b (node 240 j)| ≤ 1e-18 + 1e-16
  tail : ∀ x, |x-c| ≤ 0.06 → ∃ r, |r| ≤ 1e-30 ∧
    HasDerivAt (fun z => deriv J z - 2.1275e-7*(z-d) - read c F z) r x

theorem panel_force {b y : ℕ → ℝ} (h : WideMeasurements d c J F b y) (hx : |x-c| ≤ 0.06) :
    DifferentiableAt ℝ (deriv J) x ∧ |deriv (deriv J) x - 2.1275e-7| < 9e-9 := by
  have hi : WideInput c (read c F) b y := by
    refine ⟨?_,h.weighted,?_,?_⟩
    · simp_rw [read_at];exact h.holomorphic.expands
    · intro j hj
      rw [read_at]
      exact h.measured j hj
    intro j hj
    rw [panel_at 10 b c (by norm_num)]
    exact h.residual j hj
  obtain ⟨r,hr,ht⟩ := h.tail x hx
  have hf := (read_smooth h.holomorphic hx).hasDerivAt
  have ha : HasDerivAt (fun z : ℝ => 2.1275e-7*(z-d)) 2.1275e-7 x := by
    simpa using (((hasDerivAt_id' x).sub_const d).const_mul 2.1275e-7)
  have hd : HasDerivAt (deriv J) (r+deriv (read c F) x+2.1275e-7) x := by
    have e : (fun z => deriv J z - 2.1275e-7*(z-d) - read c F z) + read c F +
        (fun z => 2.1275e-7*(z-d)) = deriv J := by
      funext z
      simp only [Pi.add_apply, sub_add_cancel]
    rw [← e]
    exact (ht.add hf).add ha
  refine ⟨hd.differentiableAt,wide_force hi hx hf ?_⟩
  rw [hd.deriv,add_sub_cancel_right,add_sub_cancel_right]
  exact hr

theorem wide_both
    (h : ∀ c ∈ ({d-0.06,d+0.06} : Set ℝ), ∃ F b y, WideMeasurements d c J F b y)
    (hx : |x-d| ≤ 0.12) :
    DifferentiableAt ℝ (deriv J) x ∧ |deriv (deriv J) x - 2.1275e-7| < 9e-9 := by
  rcases le_total x d with h₁|h₂
  · obtain ⟨F,b,y,hb⟩ := h (d-0.06) (by simp)
    exact panel_force hb (abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hx).1,h₁]))
  obtain ⟨F,b,y,hb⟩ := h (d+0.06) (by simp)
  exact panel_force hb (abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hx).2,h₂]))

end Wits.Gaussian.V14.Interpolation.Bernstein

end
end

-- V14NewGramFamilies d5daad52304f701e2f81fabe87524ffeb2d0adb1b654b7a36e6da489de3a3b5f
section
open Set Real Finset Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 10000000
set_option maxRecDepth 15000
set_option Elab.async false
variable {n : ℕ} {r h c x E W d D : ℝ} {f : ℝ → ℝ}

def pin : ℝ := 3.29462462351828166
def span12 : ℝ := 0.625 * pin / 28

/-- The truncated real discrepancy, its complex extension and the measured
    nodes. W is the reported weighted sum before the cosine allowance. -/
structure Data (n : ℕ) (c h r E W : ℝ) (f : ℝ → ℝ) : Prop where
  analytic : ∃ F : ℂ → ℂ, Ellipse 1e15 r F ∧
    ∀ t : ℝ, f (c+h*cos t) = (F (cos t)).re
  measured : ∃ v : ℕ → ℝ, (∀ j, j ≤ n → |values f n c h j - v j| ≤ E) ∧
    weighted n h v ≤ W+1e-16

theorem Data.series (hD : Data n c h r E W f) :
    Expansion 1e15 r (fun t => f (c+h*cos t)) := by
  obtain ⟨F,hF,he⟩ := hD.analytic
  simp_rw [he]
  exact hF.expands

theorem first_tail : diffTail 1e15 2.4 110 span12 < 1e-19 := by
  unfold span12 pin
  refine lt_of_le_of_lt (diff_le (by norm_num) (by norm_num) (by norm_num) (by decide)) ?_
  norm_num

theorem twelve_error (hD : Data 110 c h 2.4 1.3e-12 W f) (hh : 0<h)
    (hx : |x-c| ≤ 0.8*h) (hd : HasDerivAt f d x) (he : |D-d| ≤ 1e-30) :
    |D| ≤ W + 4.1 * 1.3e-12 * 110 / (0.6*h) + diffTail 1e15 2.4 110 h + 1e-16 + 1e-30 := by
  obtain ⟨v,hv,hw⟩ := hD.measured
  have hu : x ∈ Icc (c-h) (c+h) := by
    obtain ⟨l,u⟩ := abs_le.mp hx
    constructor <;> linarith
  have hn := analytic_samples (by decide) (by norm_num) (by norm_num) hh hD.series hu hd
    (fun _ ht => (norm110 ht).le) (by norm_num) hv hw
  have q : |(x-c)/h| ≤ 0.8 := by rw [abs_div,abs_of_pos hh]; exact (div_le_iff₀ hh).mpr hx
  linarith only [hn.1 q,he,abs_sub_abs_le_abs_sub D d]

theorem original_error (hD : Data 110 c span12 2.4 1.3e-12 3e-9 f)
    (hx : |x-c| ≤ 0.8*span12) (hd : HasDerivAt f d x) (he : |D-d| ≤ 1e-30) :
    |D| < 1.7e-8 := by
  have hs := twelve_error hD (by norm_num [span12,pin]) hx hd he
  have ht := first_tail
  unfold span12 pin at hs ht
  linarith only [hs,ht]

theorem continued_error (hD : Data 110 (pin+0.035) 0.04375 2.4 1.3e-12 1e-9 f)
    (hx : x ∈ Icc pin (pin+0.07)) (hd : HasDerivAt f d x) (he : |D-d| ≤ 1e-30) :
    |D| < 2.8e-8 := by
  have he' : |x-(pin+0.035)| ≤ 0.8*0.04375 := by
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  linarith only [twelve_error hD (by norm_num) he' hd he,diff110]

theorem local_error (hD : Data 70 pin 0.004 5 1e-18 1e-10 f)
    (hx : |x-pin| ≤ 0.002) (hd : HasDerivAt f d x) (he : |D-d| ≤ 1e-33) :
    |D| < 2e-10 := by
  obtain ⟨v,hv,hw⟩ := hD.measured
  have hu : x ∈ Icc (pin-0.004) (pin+0.004) := by
    obtain ⟨l,u⟩ := abs_le.mp hx
    constructor <;> linarith only [l,u]
  have hn := analytic_samples (by decide) (by norm_num) (by norm_num)
    (by norm_num) hD.series hu hd (fun _ ht => (norm70 ht).le) (by norm_num) hv hw
  linarith only [hn.2,diff70,he,abs_sub_abs_le_abs_sub D d]

end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramTransform a9f7be949e400d62c4ad8b1f54bc042bf7b628529a560e352a4c53276292f9b5
section
open Set Real Finset Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option Elab.async false
variable {n : ℕ} {r h c x E W d D u ε : ℝ} {f J B : ℝ → ℝ}

def center12 (i : ℕ) : ℝ := (i+1/2)*pin/28
def force12 (x : ℝ) := -2.24e-7 * sin (π/pin*x)
def force13 (x : ℝ) := 2.1275e-7 * (x-pin)

theorem cover_original (hx : x ∈ Icc 0 pin) :
    ∃ i : ℕ, i < 28 ∧ |x-center12 i| ≤ 0.8*span12 := by
  have hp : 0 < pin := by norm_num [pin]
  have hy : 0 ≤ x * 28 / pin := div_nonneg (by linarith only [hx.1]) hp.le
  let i := ⌊x * 28 / pin⌋₊
  by_cases hi : i < 28
  · have h₁ := (le_div_iff₀ hp).mp (Nat.floor_le hy)
    have h₂ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (x*28/pin))
    refine ⟨i,hi,?_⟩
    dsimp only [center12,span12,i]
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂]
  have hg : (28:ℝ) ≤ i := by exact_mod_cast (not_lt.mp hi)
  have hu : (i:ℝ)*pin ≤ x*28 := (le_div_iff₀ hp).mp (Nat.floor_le hy)
  refine ⟨27,by decide,?_⟩
  rw [center12,span12,abs_le]
  norm_num
  constructor <;> linarith only [hu,hx.2,mul_le_mul_of_nonneg_right hg hp.le,hp]

theorem twelve_deriv (x : ℝ) :
    HasDerivAt force12 (-(2.24e-7*cos (π/pin*x)*(π/pin))) x := by
  have e := (((hasDerivAt_id' x).const_mul (π/pin)).sin).const_mul (-2.24e-7)
  refine HasDerivAt.congr_deriv (e) (Eq.symm ?_)
  ring

theorem thirteen_deriv (x : ℝ) : HasDerivAt force13 2.1275e-7 x := by
  simpa [force13] using! (((hasDerivAt_id' x).sub_const pin).const_mul 2.1275e-7)

def Removed (J B f : ℝ → ℝ) (x ε : ℝ) :=
  ∃ e, |e| ≤ ε ∧ HasDerivAt (fun z => deriv J z - B z - f z) e x

theorem Data.smooth (hD : Data n c h r E W f) (hh : 0<h) (hx : |x-c| < h) :
    DifferentiableAt ℝ f x := by
  obtain ⟨F,hF,hA⟩ := hD.analytic
  have hB (y : ℝ) (hy : |y-c| ≤ h) :
      f y = (F (((y-c)/h : ℝ) : ℂ)).re := by
    have hs : y ∈ Icc (c-h) (c+h) := by
      obtain ⟨l,a⟩ := abs_le.mp hy
      constructor <;> linarith only [l,a]
    have ht := hA (arccos ((y-c)/h))
    rwa [to_phase hh hs,mul_div_cancel₀ _ hh.ne',add_sub_cancel] at ht
  have he : f =ᶠ[𝓝 x] (fun y => (F (((y-c)/h : ℝ) : ℂ)).re) := by
    have hn := ((continuous_id.sub (continuous_const (y:=c))).abs.continuousAt
      (x:=x)).eventually (gt_mem_nhds hx)
    exact hn.mono (fun y hy => hB y (le_of_lt hy))
  apply DifferentiableAt.congr_of_eventuallyEq _ he
  let t := arccos ((x-c)/h)
  have hn : ‖circleMap 0 1 t‖ ∈ Icc (1:ℝ) r := by
    rw [norm_circleMap_zero,abs_one]
    exact ⟨le_rfl,hF.radius.le⟩
  have hd := hF.regular _ hn
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  have hm : x ∈ Icc (c-h) (c+h) := by constructor <;> linarith only [hl,hu]
  rw [jouk_angle,show cos t = (x-c)/h from to_phase hh hm] at hd
  exact (hd.hasDerivAt.real_of_complex.comp x
    (((hasDerivAt_id' x).sub_const c).div_const h)).differentiableAt

theorem recover (hr : Removed J B f x ε) (hb : HasDerivAt B d x)
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (deriv J) x ∧ |(deriv (deriv J) x-d)-deriv f x| ≤ ε := by
  obtain ⟨w,hw,ht⟩ := hr
  have hd : HasDerivAt (deriv J) (w+deriv f x+d) x := by
    have he : (fun z => deriv J z - B z - f z) + f + B = deriv J := by
      funext z
      simp only [Pi.add_apply,sub_add_cancel]
    rw [←he]
    exact (ht.add hf.hasDerivAt).add hb
  exact ⟨hd.differentiableAt,by rw [hd.deriv,add_sub_cancel_right,add_sub_cancel_right];exact hw⟩

end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramForce 96f72083ea84233d19449152cce865708eeb31b891f74aac4ae55aff20ac4596
section
open Set Real Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 5000000
set_option maxRecDepth 11000
set_option Elab.async false
variable {x : ℝ} {J : ℝ → ℝ}

def Original (J : ℝ → ℝ) :=
  ∀ i : ℕ, i < 28 → ∃ f, Data 110 (center12 i) span12 2.4 1.3e-12 3e-9 f ∧
    ∀ x ∈ Icc 0 pin, |x-center12 i| ≤ 0.8*span12 → Removed J force12 f x 1e-30

def Extended (J : ℝ → ℝ) :=
  ∃ f, Data 110 (pin+0.035) 0.04375 2.4 1.3e-12 1e-9 f ∧
    ∀ x ∈ Icc pin (pin+0.07), Removed J force12 f x 1e-30

def LocalThirteen (J : ℝ → ℝ) :=
  ∃ f, Data 70 pin 0.004 5 1e-18 1e-10 f ∧
    ∀ x, |x-pin| ≤ 0.002 → Removed J force13 f x 1e-33

def WideThirteen (J : ℝ → ℝ) :=
  ∀ c ∈ ({pin-0.06,pin+0.06} : Set ℝ),
    ∃ F b y, Bernstein.WideMeasurements pin c J F b y

theorem original_all (h : Original J) (x : ℝ) (hx : x ∈ Icc 0 pin) :
    DifferentiableAt ℝ (deriv J) x ∧
    |deriv (deriv J) x + 2.24e-7*cos (π/pin*x)*(π/pin)| < 1.7e-8 := by
  obtain ⟨i,hi,hi'⟩ := cover_original hx
  obtain ⟨f,hf,he⟩ := h i hi
  have hp : 0<span12 := by norm_num [span12,pin]
  have hd := hf.smooth hp (hi'.trans_lt (by linarith only [hp]))
  obtain ⟨hu,ha⟩ := recover (he x hx hi') (twelve_deriv x) hd
  rw [sub_neg_eq_add] at ha
  exact ⟨hu,original_error hf hi' hd.hasDerivAt ha⟩

theorem continued_all (h : Extended J) (x : ℝ) (hx : x ∈ Icc pin (pin+0.07)) :
    DifferentiableAt ℝ (deriv J) x ∧
    |deriv (deriv J) x + 2.24e-7*cos (π/pin*x)*(π/pin)| < 2.8e-8 := by
  obtain ⟨f,hf,he⟩ := h
  have hd := hf.smooth (by norm_num) (show |x-(pin+0.035)| < 0.04375 by
    rw [abs_lt];constructor <;> linarith only [hx.1,hx.2])
  obtain ⟨hu,ha⟩ := recover (he x hx) (twelve_deriv x) hd
  rw [sub_neg_eq_add] at ha
  exact ⟨hu,continued_error hf hx hd.hasDerivAt ha⟩

theorem local_all (h : LocalThirteen J) (x : ℝ) (hx : |x-pin| ≤ 0.002) :
    DifferentiableAt ℝ (deriv J) x ∧ |deriv (deriv J) x - 2.1275e-7| < 2e-10 := by
  obtain ⟨f,hf,he⟩ := h
  have hd := hf.smooth (by norm_num) (hx.trans_lt (by norm_num))
  obtain ⟨hu,ha⟩ := recover (he x hx) (thirteen_deriv x) hd
  exact ⟨hu,local_error hf hx hd.hasDerivAt ha⟩

theorem wide_all (h : WideThirteen J) (x : ℝ) (hx : |x-pin| ≤ 0.12) :
    DifferentiableAt ℝ (deriv J) x ∧ |deriv (deriv J) x - 2.1275e-7| < 9e-9 :=
  Bernstein.wide_both h hx

end Wits.Gaussian.V14.Interpolation

end
end

-- V14NewGramBernsteinResidual 3a53b26b8dd1a448dd8220a815c5f0ce7255d7351470210a8bcd91ff6f3b4e3a
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
set_option Elab.async false
variable {n j k : ℕ} {A B P Y R : ℝ} {C a z : ℕ → ℝ}

theorem width_original (hp : Fl pin P) (hb : Fl (P*0.625) B) : Width span12 28 B := by
  have p : |pin| ≤ 3.3 := by rw [abs_of_pos (by norm_num [pin] : 0 < pin)];norm_num [pin]
  have e := hp.err p
  have u : |(0.625:ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num : (0:ℝ)<0.625)];norm_num
  have f := hb.err (mul_bound (transport e p) u)
  have h : |B-pin*0.625| ≤ 1e-33 := (chain f (times_bound e u)).trans (by norm_num)
  refine ⟨by norm_num [span12,pin],by norm_num,?_,?_⟩
  · unfold pin at h
    linarith only [(abs_le.mp h).1]
  rw [show 28*span12 = pin*0.625 by unfold span12;ring]
  exact h

theorem width_continued (hb : Fl 0.04375 B) : Width 0.04375 1 B := by
  have e := hb.err (show |(0.04375:ℝ)| ≤ 1 by rw [abs_of_pos (by norm_num : (0:ℝ)<0.04375)];norm_num)
  exact ⟨by norm_num,by norm_num,by linarith only [(abs_le.mp e).1],
    by rw [one_mul];exact e.trans (by norm_num)⟩

theorem width_local : Width 0.004 250 1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num

theorem width_wide : Width 0.10 10 1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num

/-- Signed differences used for the discrepancy at the wide-panel nodes.
    The stored coefficient is used in both the penalty and the residual. -/
def CheckResidual (j : ℕ) (C a z : ℕ → ℝ) (R : ℝ) :=
  ∃ p : ℕ → ℝ, (∀ k ≤ 10, Fl (z k*C (k*j % (2*240))) (-p k)) ∧
    SumTrace 11 (a j) p R

theorem residual (hc : Table 240 C) (ha : |a j| ≤ 1e5)
    (hz : ∀ k ≤ 10, |z k| ≤ 3e5) (hr : CheckResidual j C a z R) :
    |R-(a j-prefixSum 10 z (node 240 j))| ≤ 1e-16 := by
  obtain ⟨p,hp,hs⟩ := hr
  let v := fun k : ℕ => -(z k * mode k (node 240 j))
  have h₁ (k : ℕ) (hk : k<11) : |v k| ≤ 3e5 := by
    unfold v mode
    rw [abs_neg]
    exact (mul_bound (hz k (by omega)) (abs_cos_le_one _)).trans (by norm_num)
  have h₂ (k : ℕ) (hk : k<11) : |p k-v k| ≤ 3.1e-25 := by
    have e := hc.read (by decide) k j
    have b := transport e (abs_cos_le_one _)
    have u := (hp k (by omega)).err (mul_bound (hz k (by omega)) b)
    have g := chain u (bound_times (hz k (by omega)) e)
    rw [←abs_neg,neg_sub,show v k = -(z k * cos (k*node 240 j)) from rfl,
      show -(z k * cos (k*node 240 j)) - p k = -p k - z k * cos (k*node 240 j) by ring]
    exact g.trans (by norm_num)
  have d := accumulate (x:=4e6) (B:=4e-25) hs h₁ h₂ ha
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [v,sum_neg_distrib,←sub_eq_add_neg] at d
  exact d.trans (by norm_num)

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end

-- V14NewGramBernsteinTraces 041ca45203510c0a2883e6ab6d3e13f409c8e52c94d6ca679740d7bd17775fde
section
open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Bernstein.Round
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option Elab.async false
variable {n : ℕ} {A B h c Y r E W : ℝ} {F : ℂ → ℂ} {J f : ℝ → ℝ} {C a z : ℕ → ℝ}

/-- Trace of the arithmetic operations, with the measured force samples
    treated as input. -/
structure Full (n : ℕ) (A B : ℝ) (a z C : ℕ → ℝ) (Y : ℝ) : Prop where
  table : TableTrace n C
  size : ∀ j ≤ n, |a j| ≤ 1e5
  dot : ∀ k ≤ n, Dot n k C a (z k)
  sum : Report n A B z Y

theorem data_of_trace (hn : Budget n h) (hw : Width h A B)
    (hf : Ellipse 1e15 r F)
    (he : ∀ t : ℝ, f (c+h*cos t) = (F (cos t)).re)
    (ha : ∀ j ≤ n, |values f n c h j - a j| ≤ E)
    (ht : Full n A B a z C Y) (hy : Y ≤ W) : Data n c h r E W f := by
  refine ⟨⟨F,hf,he⟩,a,ha,?_⟩
  have e := cosine_sums hn hw ht.table ht.size ht.dot ht.sum
  linarith only [hy,(abs_lt.mp e).1]

structure Short (a z C : ℕ → ℝ) (Y : ℝ) : Prop where
  table : TableTrace 240 C
  size : ∀ j ≤ 240, |a j| ≤ 1e5
  dot : ∀ k ≤ 10, Dot 240 k C a (z k)
  sum : Report 10 10 1 z Y
  differences : ∀ j ≤ 240, ∃ R, CheckResidual j C a z R ∧ |R| ≤ 1e-18

theorem wide_of_trace (hf : Ellipse 1e15 1.9 F)
    (ha : ∀ j : ℕ, j ≤ 240 → |(F (cos (node 240 j))).re-a j| ≤ 2.1e-12+1e-18)
    (ht : Short a z C Y) (hy : Y ≤ 2.7e-9)
    (hd : ∀ x, |x-c| ≤ 0.06 → Removed J force13 (read c F) x 1e-30) :
    WideMeasurements pin c J F z a := by
  have hc := table (by decide) ht.table
  have hu (k : ℕ) (hk : k ≤ 10) := (linear (by decide) le_rfl hc ht.size (ht.dot k hk)).2
  have hu' := report_error (by decide) width_wide (by norm_num) hu ht.sum
  refine ⟨hf,?_,ha,?_,hd⟩
  · change totalPrice 10 0.10 z ≤ _
    norm_num at hu'
    linarith only [hy,(abs_le.mp hu').1]
  intro j hj
  obtain ⟨R,hr,he⟩ := ht.differences j hj
  have e := residual hc (ht.size j hj) hu hr
  rw [abs_sub_comm] at e
  exact (transport e he).trans_eq (add_comm _ _)

end Wits.Gaussian.V14.Interpolation.Bernstein.Round

end
end
