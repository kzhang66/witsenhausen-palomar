/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Real identities for one observation row. In a cell the signal is `U i + β i k`; all sums over
the nodes of a cell reduce to three moments of `ω i k * exp (R i * β i k)`. -/
namespace W19
open Finset
set_option autoImplicit false
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Data of one row: `R i = y - U i`, weights `ω` with the cell tilt removed, row factors `G`. -/
structure RowData (ι κ : Type*) where
  ω : ι → κ → ℝ
  β : ι → κ → ℝ
  R : ι → ℝ
  G : ι → ℝ

namespace RowData
variable (D : RowData ι κ)
def P (s : ℕ) (i : ι) : ℝ := ∑ k, D.ω i k * Real.exp (D.R i * D.β i k) * D.β i k^s
/-- Density of a node without the common factor. -/
def ρ (i : ι) (k : κ) : ℝ := D.G i * (D.ω i k * Real.exp (D.R i * D.β i k))
def den : ℝ := ∑ i, D.G i * D.P 0 i
def shift (w : ι) : ℝ := ∑ i, D.G i * ((D.R i - D.R w) * D.P 0 i - D.P 1 i)
def mean (w : ι) : ℝ := D.shift w / D.den
def col (h : ℝ) (i : ι) : ℝ :=
  D.G i * (D.P 0 i + (h-D.R i) * (D.R i*D.P 0 i - D.P 1 i) + (D.R i*D.P 1 i - D.P 2 i))

theorem sum_rho (i : ι) : ∑ k, D.ρ i k = D.G i * D.P 0 i := by
  unfold ρ P
  rw [←mul_sum]
  simp

theorem den_eq : ∑ i, ∑ k, D.ρ i k = D.den := sum_congr rfl fun i _ => D.sum_rho i

/-- The conditional mean of the noise, relative to any cell `w`. -/
theorem mean_eq (w : ι) (h : D.den ≠ 0) :
    (∑ i, ∑ k, D.ρ i k * (D.R i - D.β i k)) / D.den = D.R w + D.mean w := by
  have hs : ∑ i, ∑ k, D.ρ i k * (D.R i - D.β i k) = D.R w * D.den + D.shift w := by
    unfold shift den
    rw [mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h₀ : ∑ k, D.ρ i k * (D.R i - D.β i k) = D.G i * (D.R i * D.P 0 i - D.P 1 i) := by
      unfold ρ P
      rw [mul_sum,←sum_sub_distrib,mul_sum]
      refine sum_congr rfl fun k _ => ?_
      ring
    rw [h₀]
    ring
  rw [hs,add_div,mul_div_cancel_right₀ _ h]
  rfl

theorem col_eq (h : ℝ) (i : ι) :
    ∑ k, ((h-(D.R i-D.β i k))*(D.R i-D.β i k)+1) * D.ρ i k = D.col h i := by
  unfold col ρ P
  simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring
end RowData

/-! ### Taylor expansion of the moments -/

theorem taylor_abs (n : ℕ) (x : ℝ) :
    |∑ m ∈ range n, x^m/(m.factorial:ℝ)| ≤ Real.exp |x| := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ m ∈ range n, |x^m/(m.factorial:ℝ)| = |x|^m/(m.factorial:ℝ) := fun m _ => by
    rw [abs_div,abs_pow,abs_of_pos (by positivity : (0:ℝ) < m.factorial)]
  rw [sum_congr rfl h]
  exact Real.sum_le_exp_of_nonneg (abs_nonneg x) n

/-- Remainder of the product of two exponential series. -/
theorem split_exp {a b A B : ℝ} (N : ℕ) (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hT : ∀ (n : ℕ) (x : ℝ), |Real.exp x - ∑ m ∈ range n, x^m/(m.factorial:ℝ)| ≤
      |x|^n/(n.factorial:ℝ) * Real.exp |x|) :
    |Real.exp (a+b) - (1+b+b^2/2) * ∑ l ∈ range N, a^l/(l.factorial:ℝ)| ≤
      (A^N/(N.factorial:ℝ) + B^3/6) * (Real.exp A * Real.exp B) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans ha
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  set s := ∑ l ∈ range N, a^l/(l.factorial:ℝ) with hs
  have h3 : (∑ m ∈ range 3, b^m/(m.factorial:ℝ)) = 1+b+b^2/2 := by
    norm_num [sum_range_succ,Nat.factorial]
  have h₁ : |Real.exp a - s| ≤ A^N/(N.factorial:ℝ) * Real.exp A :=
    (hT N a).trans (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ha N)
      (by positivity)) (Real.exp_le_exp.mpr ha) (Real.exp_pos _).le (by positivity))
  have h₂ : |Real.exp b - (1+b+b^2/2)| ≤ B^3/6 * Real.exp B := by
    have h := hT 3 b
    rw [h3] at h
    refine h.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr hb) (Real.exp_pos _).le (by positivity))
    rw [show ((Nat.factorial 3:ℕ):ℝ) = 6 by norm_num [Nat.factorial]]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb 3) (by norm_num)
  have h₄ : |1+b+b^2/2| ≤ Real.exp B := by
    rw [←h3]
    exact (taylor_abs 3 b).trans (Real.exp_le_exp.mpr hb)
  have h₅ : |Real.exp a| ≤ Real.exp A := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans ha)
  have he : Real.exp (a+b) - (1+b+b^2/2)*s =
      Real.exp a * (Real.exp b - (1+b+b^2/2)) + (1+b+b^2/2) * (Real.exp a - s) := by
    rw [Real.exp_add]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have e₁ := mul_le_mul h₅ h₂ (abs_nonneg _) (Real.exp_pos _).le
  have e₂ := mul_le_mul h₄ h₁ (abs_nonneg _) (Real.exp_pos _).le
  calc
    _ ≤ _ := add_le_add e₁ e₂
    _ = _ := by ring

/-- One moment from the stored power sums `μ m = ∑ ω β^m`. -/
theorem moment_split {κ : Type*} [Fintype κ] (ω β : κ → ℝ) (hω : ∀ k, 0 ≤ ω k) {b : ℝ} (hβ : ∀ k, |β k| ≤ b)
    (r e : ℝ) (s N : ℕ)
    (hT : ∀ (n : ℕ) (x : ℝ), |Real.exp x - ∑ m ∈ range n, x^m/(m.factorial:ℝ)| ≤
      |x|^n/(n.factorial:ℝ) * Real.exp |x|) :
    let μ : ℕ → ℝ := fun m => ∑ k, ω k * β k^m
    let S : ℕ → ℝ := fun m => ∑ l ∈ range N, r^l/(l.factorial:ℝ) * μ (l+m)
    |∑ k, ω k * Real.exp ((r+e)*β k) * β k^s - (S s + e*(S (s+1) + e/2*S (s+2)))| ≤
      b^s * μ 0 * (((|r| *b)^N/(N.factorial:ℝ) + (|e| *b)^3/6) *
        (Real.exp (|r| *b) * Real.exp (|e| *b))) := by
  intro μ S
  have hS : S s + e*(S (s+1) + e/2*S (s+2)) =
      ∑ k, ω k * ((1+e*β k+(e*β k)^2/2) * ∑ l ∈ range N, (r*β k)^l/(l.factorial:ℝ)) * β k^s := by
    have h₀ : ∀ m, S m = ∑ k, ω k * (∑ l ∈ range N, (r*β k)^l/(l.factorial:ℝ)) * β k^m := by
      intro m
      simp only [S,μ,mul_sum,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      rw [mul_pow,pow_add]
      ring
    rw [h₀,h₀,h₀,mul_sum,←sum_add_distrib,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_add,pow_add]
    ring
  rw [hS,←sum_sub_distrib]
  set E := ((|r| *b)^N/(N.factorial:ℝ) + (|e| *b)^3/6) * (Real.exp (|r| *b) * Real.exp (|e| *b))
  have hb : ∀ k : κ, 0 ≤ b := fun k => (abs_nonneg _).trans (hβ k)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hk : ∀ k ∈ (univ : Finset κ), |ω k * Real.exp ((r+e)*β k) * β k^s -
      ω k * ((1+e*β k+(e*β k)^2/2) * ∑ l ∈ range N, (r*β k)^l/(l.factorial:ℝ)) * β k^s| ≤
      ω k * (b^s*E) := by
    intro k _
    have h₁ := split_exp (a:=r*β k) (b:=e*β k) (A:=|r| *b) (B:=|e| *b) N
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hβ k) (abs_nonneg _))
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hβ k) (abs_nonneg _)) hT
    have h₂ : |β k^s| ≤ b^s := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hβ k) s
    have he : ω k * Real.exp ((r+e)*β k) * β k^s -
        ω k * ((1+e*β k+(e*β k)^2/2) * ∑ l ∈ range N, (r*β k)^l/(l.factorial:ℝ)) * β k^s =
        ω k * (β k^s * (Real.exp (r*β k+e*β k) -
          (1+e*β k+(e*β k)^2/2) * ∑ l ∈ range N, (r*β k)^l/(l.factorial:ℝ))) := by
      rw [add_mul]
      ring
    rw [he,abs_mul,abs_of_nonneg (hω k),abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h₂ h₁ (abs_nonneg _) (pow_nonneg (hb k) s)) (hω k)
  refine (sum_le_sum hk).trans (le_of_eq ?_)
  rw [←sum_mul]
  simp only [μ,pow_zero,mul_one]
  ring

/-! ### Observation side -/

/-- The site factor as a power series in the site offset. -/
def Λ (R e : ℝ) (m : ℕ) : ℝ :=
  (1+e*R)*(R^m/(m.factorial:ℝ)) +
    (if 1 ≤ m then (R-e)*(R^(m-1)/((m-1).factorial:ℝ)) else 0) -
    (if 2 ≤ m then R^(m-2)/((m-2).factorial:ℝ) else 0)

theorem tilt_site (R e β : ℝ) : (e+β)*(R-β)+1 = (1+e*R)+(R-e)*β-β^2 := by ring

theorem site_partial (R e β : ℝ) (n : ℕ) :
    ∑ m ∈ range (n+2), Λ R e m * β^m =
      (1+e*R) * ∑ m ∈ range (n+2), (R*β)^m/(m.factorial:ℝ) +
      (R-e)*β * ∑ m ∈ range (n+1), (R*β)^m/(m.factorial:ℝ) -
      β^2 * ∑ m ∈ range n, (R*β)^m/(m.factorial:ℝ) := by
  have h₁ : ∑ m ∈ range (n+2), (if 1 ≤ m then (R-e)*(R^(m-1)/((m-1).factorial:ℝ)) else 0)*β^m =
      (R-e)*β * ∑ m ∈ range (n+1), (R*β)^m/(m.factorial:ℝ) := by
    rw [sum_range_succ',mul_sum]
    have h₃ : ∀ m : ℕ, 1 ≤ m+1 := fun m => by omega
    simp only [h₃,Nat.add_sub_cancel,if_true]
    norm_num
    refine sum_congr rfl fun m _ => ?_
    rw [mul_pow,pow_succ]
    ring
  have h₂ : ∑ m ∈ range (n+2), (if 2 ≤ m then R^(m-2)/((m-2).factorial:ℝ) else 0)*β^m =
      β^2 * ∑ m ∈ range n, (R*β)^m/(m.factorial:ℝ) := by
    rw [sum_range_succ',sum_range_succ',mul_sum]
    have h₃ : ∀ m : ℕ, 2 ≤ m+1+1 := fun m => by omega
    have h₄ : ∀ m : ℕ, m+1+1-2 = m := fun m => by omega
    simp only [h₃,h₄,if_true]
    norm_num
    refine sum_congr rfl fun m _ => ?_
    rw [mul_pow,pow_succ,pow_succ]
    ring
  rw [←h₁,←h₂,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  unfold Λ
  rw [mul_pow]
  ring

/-- Error of the truncated site series. -/
theorem site_error {R e β b : ℝ} (n : ℕ) (hβ : |β| ≤ b)
    (hT : ∀ (n : ℕ) (x : ℝ), |Real.exp x - ∑ m ∈ range n, x^m/(m.factorial:ℝ)| ≤
      |x|^n/(n.factorial:ℝ) * Real.exp |x|) :
    |((e+β)*(R-β)+1) * Real.exp (R*β) - ∑ m ∈ range (n+2), Λ R e m * β^m| ≤
      (|1+e*R| *((|R| *b)^(n+2)/((n+2).factorial:ℝ)) +
        |R-e| *b*((|R| *b)^(n+1)/((n+1).factorial:ℝ)) +
        b^2*((|R| *b)^n/(n.factorial:ℝ))) * Real.exp (|R| *b) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans hβ
  have hx : |R*β| ≤ |R| *b := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hβ (abs_nonneg _)
  have ht : ∀ k : ℕ, |Real.exp (R*β) - ∑ m ∈ range k, (R*β)^m/(m.factorial:ℝ)| ≤
      (|R| *b)^k/(k.factorial:ℝ) * Real.exp (|R| *b) := fun k =>
    (hT k (R*β)).trans (mul_le_mul (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hx k) (by positivity)) (Real.exp_le_exp.mpr hx)
      (Real.exp_pos _).le (by positivity))
  rw [site_partial,tilt_site]
  set E := Real.exp (R*β)
  set s₂ := ∑ m ∈ range (n+2), (R*β)^m/(m.factorial:ℝ)
  set s₁ := ∑ m ∈ range (n+1), (R*β)^m/(m.factorial:ℝ)
  set s₀ := ∑ m ∈ range n, (R*β)^m/(m.factorial:ℝ)
  have he : ((1+e*R)+(R-e)*β-β^2)*E - ((1+e*R)*s₂+(R-e)*β*s₁-β^2*s₀) =
      (1+e*R)*(E-s₂) + (R-e)*β*(E-s₁) + -(β^2*(E-s₀)) := by ring
  rw [he]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg,abs_mul,abs_mul,abs_mul,abs_mul,abs_pow]
  have h₁ := mul_le_mul_of_nonneg_left (ht (n+2)) (abs_nonneg (1+e*R))
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hβ (abs_nonneg (R-e))) (ht (n+1))
    (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul (pow_le_pow_left₀ (abs_nonneg β) hβ 2) (ht n) (abs_nonneg _) (by positivity)
  calc
    _ ≤ _ := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring
end
end W19
