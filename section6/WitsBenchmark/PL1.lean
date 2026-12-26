/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PL0

@[expose] public section

/-! Layer 1 and 2: multiplication of packed polynomials with real semantics, Chebyshev values, exponential. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Pan
open Polynomial Finset

/-- `U` holds the function `f` on `[-1,1]` up to `r` -/
def Has (U : ℕ) (f : ℝ → ℝ) (r : ℝ) : Prop := ∃ p, Pol U p ∧ ∀ v : ℝ, |v| ≤ 1 → |f v - aeval v p / 2^104| ≤ r

theorem Has.mono {U : ℕ} {f : ℝ → ℝ} {r r' : ℝ} (h : Has U f r) (hr : r ≤ r') : Has U f r' :=
  let ⟨p, h1, h2⟩ := h; ⟨p, h1, fun v hv => (h2 v hv).trans hr⟩
theorem Has.congr {U : ℕ} {f g : ℝ → ℝ} {r : ℝ} (h : Has U f r) (hg : ∀ v, |v| ≤ 1 → g v = f v) : Has U g r :=
  let ⟨p, h1, h2⟩ := h; ⟨p, h1, fun v hv => by rw [hg v hv]; exact h2 v hv⟩

theorem aeval_eq {n : ℕ} (hn : 0 < n) {p : ℤ[X]} (hp : ∀ k, n ≤ k → p.coeff k = 0) (v : ℝ) : aeval v p = ∑ k ∈ range n, (p.coeff k : ℝ) * v^k := by
  rw [aeval_eq_sum_range' (n := n)]
  · simp
  · by_cases h0 : p = 0
    · subst h0; simpa using hn
    · by_contra hh; exact h0 (leadingCoeff_eq_zero.mp (hp _ (not_lt.mp hh)))

theorem Pol.coeff_abs {U : ℕ} {p : ℤ[X]} (h : Pol U p) (k : ℕ) : |p.coeff k| ≤ 2^124 := abs_le.mpr ⟨h.lo k, (h.hi k).le⟩

theorem as_sum {n : ℕ} {p : ℤ[X]} (hp : ∀ k, n ≤ k → p.coeff k = 0) : p = ∑ i ∈ range n, C (p.coeff i) * X^i := by
  ext k
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases h : k < n
  · rw [if_pos (mem_range.mpr h)]
  · rw [if_neg (fun hh => h (mem_range.mp hh)), hp k (not_lt.mp h)]

theorem term_abs {q : ℤ[X]} {A B c : ℤ} (hA : |c| ≤ A) (hB : ∀ k, |q.coeff k| ≤ B) (i k : ℕ) : |(C c * X^i * q).coeff k| ≤ A*B := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', abs_mul]
  by_cases h : i ≤ k
  · rw [if_pos h]; exact mul_le_mul hA (hB _) (abs_nonneg _) hA0
  · rw [if_neg h, abs_zero, mul_zero]; exact mul_nonneg hA0 hB0

/-- coefficients of a product of two polynomials, the first of degree below `n` -/
theorem mul_coeff_abs' {n : ℕ} {p q : ℤ[X]} {A B : ℤ} (hp : ∀ k, n ≤ k → p.coeff k = 0) (hA : ∀ k, |p.coeff k| ≤ A) (hB : ∀ k, |q.coeff k| ≤ B) (k : ℕ) :
    |(p*q).coeff k| ≤ n*(A*B) := by
  have e : (p*q).coeff k = ∑ i ∈ range n, (C (p.coeff i) * X^i * q).coeff k := by
    conv_lhs => rw [as_sum hp]
    rw [sum_mul, finsetSum_coeff]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => term_abs (hA i) hB i k).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
theorem mul_coeff_abs {p q : ℤ[X]} {A B : ℤ} (hp : ∀ k, 24 ≤ k → p.coeff k = 0) (hA : ∀ k, |p.coeff k| ≤ A) (hB : ∀ k, |q.coeff k| ≤ B) (k : ℕ) :
    |(p*q).coeff k| ≤ 24*(A*B) := mul_coeff_abs' hp hA hB k
theorem mul_coeff_zero {p q : ℤ[X]} (hp : ∀ k, 24 ≤ k → p.coeff k = 0) (hq : ∀ k, 24 ≤ k → q.coeff k = 0) (k : ℕ) (hk : 48 ≤ k) : (p*q).coeff k = 0 := by
  rw [coeff_mul]; refine sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h : 24 ≤ x.1
  · rw [hp _ h, zero_mul]
  · rw [hq x.2 (by omega), mul_zero]

/-- rounding error of a reduction -/
noncomputable def ep (s t : ℕ) : ℝ := 24/2^104 + 24*2^t/2^(s+104)

/-- the constants of a reduction belong together -/
structure RC (T M s t B : ℕ) : Prop where
  hT : T = pf 256 48 (td s t)
  hM : M = pf 256 48 (md s)
  hB : B = pf 256 48 (bd s t)
  hs : s ≤ 129
  ht : t ≤ 253

theorem bias_pos {q : ℤ[X]} {s t B : ℕ} (hB : B = pf 256 48 (bd s t)) (hq0 : ∀ k, 48 ≤ k → q.coeff k = 0) (hq : ∀ k, |q.coeff k| ≤ 2^254) : 0 ≤ pkz q + B := by
  rw [hB, ← pk_eq (n := 48) (by norm_num) hq0]
  · exact Int.natCast_nonneg _
  · intro k _
    have h1 := (abs_le.mp (hq k)).1
    have h2 : (2^254 : ℤ) ≤ (bd s t k : ℤ) := by
      have : 2^254 ≤ bd s t k := by unfold bd; split_ifs <;> exact Nat.le_add_left _ _
      exact_mod_cast this
    linarith

theorem red_has {β : Sort*} {T M s t B : ℕ} (hc : RC T M s t B) {z : β} {a b : ℕ} {k : ℕ → β} {q : ℤ[X]} (hq0 : ∀ k, 48 ≤ k → q.coeff k = 0)
    (hq : ∀ k, |q.coeff k| ≤ 2^254) (hE : (a : ℤ) - b = pkz q + B) {f : ℝ → ℝ} {r : ℝ} (hf : ∀ v : ℝ, |v| ≤ 1 → |f v - aeval v q / 2^(s+104)| ≤ r) :
    red T M s z (Nat.sub a b) k = z ∨ ∃ U, red T M s z (Nat.sub a b) k = k U ∧ Has U f (r + ep s t) := by
  have h0 := bias_pos hc.hB hq0 hq
  have hE' : ((Nat.sub a b : ℕ) : ℤ) = pkz q + B := by
    rw [← hE] at h0 ⊢; exact Nat.cast_sub (by exact_mod_cast sub_nonneg.mp h0)
  rcases red_ok hc.hT hc.hM hc.hB hc.hs hc.ht (z := z) (k := k) hq0 hq hE' with h | ⟨U, p, h1, h2, h3, h4⟩
  · exact Or.inl h
  refine Or.inr ⟨U, h1, p, h2, fun v hv => ?_⟩
  have hvk : ∀ k, |v^k| ≤ 1 := fun k => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hv
  have key : |aeval v q / 2^(s+104) - aeval v p / 2^104| ≤ ep s t := by
    rw [aeval_eq (n := 24+24) (by norm_num) (fun k hk => hq0 k hk), aeval_eq (n := 24) (by norm_num) h2.deg, sum_range_add, add_div, add_sub_right_comm, sum_div, sum_div,
      ← sum_sub_distrib, sum_div]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 1/2^104) fun k hk => ?_).trans (by simp; norm_num))
      rw [h3 k (mem_range.mp hk)]
      have hs : (0:ℤ) < 2^s := by positivity
      have e1 := Int.emod_add_mul_ediv (q.coeff k) (2^s)
      have e2 := Int.emod_nonneg (q.coeff k) hs.ne'
      have e3 := Int.emod_lt_of_pos (q.coeff k) hs
      set m := q.coeff k % 2^s
      set d := q.coeff k / 2^s
      have e4 : (q.coeff k : ℝ) = m + 2^s * d := by rw [← e1]; push_cast; ring
      have e5 : (0:ℝ) ≤ m := by exact_mod_cast e2
      have e6 : (m:ℝ) ≤ 2^s := by exact_mod_cast e3.le
      have : (q.coeff k : ℝ) * v^k / 2^(s+104) - (d:ℝ) * v^k / 2^104 = (m / 2^s) * v^k / 2^104 := by
        rw [e4, pow_add]; field_simp; (try ring)
      rw [this, abs_div, abs_mul, abs_of_nonneg (div_nonneg e5 (by positivity)), abs_of_pos (show (0:ℝ) < 2^104 by positivity)]
      exact div_le_div_of_nonneg_right (mul_le_one₀ ((div_le_one (by positivity)).mpr e6) (abs_nonneg _) (hvk k)) (by positivity)
    · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 2^t/2^(s+104)) fun k hk => ?_).trans (by simp; rw [mul_div_assoc]))
      rw [abs_div, abs_mul, abs_of_pos (show (0:ℝ) < 2^(s+104) by positivity)]
      have : |(q.coeff (24+k) : ℝ)| ≤ 2^t := by exact_mod_cast h4 (24+k) (by omega)
      exact div_le_div_of_nonneg_right ((mul_le_mul this (hvk _) (abs_nonneg _) (by positivity)).trans (by rw [mul_one])) (by positivity)
  calc |f v - aeval v p / 2^104| = |(f v - aeval v q / 2^(s+104)) + (aeval v q / 2^(s+104) - aeval v p / 2^104)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hf v hv) key)

theorem rc4 : RC T4 M4 104 120 B4 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
theorem rc2 : RC T2 M2 102 120 B2 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
theorem rc15 : RC T15 M15 115 128 B15 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
theorem rc4w : RC T4w M4 104 136 B4w := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
theorem rc2w : RC T2w M2 102 136 B2w := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
theorem rc4r : RC T4r M4 104 152 B4r := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩
theorem rc20 : RC T20 M20 120 172 B20 := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by norm_num, by norm_num⟩

theorem prod_err {x y x' y' F G r r' : ℝ} (hx : |x - x'| ≤ r) (hy : |y - y'| ≤ r') (hF : |x| ≤ F) (hG : |y| ≤ G) : |x*y - x'*y'| ≤ F*r' + G*r + r*r' := by
  have e : x*y - x'*y' = x*(y-y') + y*(x-x') - (x-x')*(y-y') := by ring
  have hr : 0 ≤ r := (abs_nonneg _).trans hx
  have hr' : 0 ≤ r' := (abs_nonneg _).trans hy
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]; exact mul_le_mul hF hy (abs_nonneg _) ((abs_nonneg _).trans hF)
  · rw [abs_mul]; exact mul_le_mul hG hx (abs_nonneg _) ((abs_nonneg _).trans hG)
  · rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hr

/-- the reduction constants with the product of the biases -/
theorem C4_eq : C4 = N0*N0+B4 := by decide +kernel
/-- **packed multiplication** -/
theorem mr_ok {β : Sort*} {z : β} {U V : ℕ} {k : ℕ → β} {f g : ℝ → ℝ} {r r' F G : ℝ} (hU : Has U f r) (hV : Has V g r')
    (hF : ∀ v : ℝ, |v| ≤ 1 → |f v| ≤ F) (hG : ∀ v : ℝ, |v| ≤ 1 → |g v| ≤ G) :
    mr z U V k = z ∨ ∃ W, mr z U V k = k W ∧ Has W (fun v => f v * g v) (F*r' + G*r + r*r' + ep 104 120) := by
  obtain ⟨p, hp, hp'⟩ := hU
  obtain ⟨q, hq, hq'⟩ := hV
  refine red_has rc4 (q := p*q) (mul_coeff_zero hp.deg hq.deg)
    (fun k => (mul_coeff_abs hp.deg hp.coeff_abs hq.coeff_abs k).trans (by norm_num)) ?_ fun v hv => ?_
  · have h1 := hp.eq; have h2 := hq.eq
    show ((U*V+C4 : ℕ) : ℤ) - ((N0*(U+V) : ℕ) : ℤ) = _
    rw [C4_eq]; push_cast; rw [h1, h2, show pkz (p*q) = pkz p * pkz q from eval_mul]; ring
  · have := prod_err (hp' v hv) (hq' v hv) (hF v hv) (hG v hv)
    rwa [map_mul, show (2:ℝ)^(104+104) = 2^104*2^104 from pow_add _ _ _, mul_div_mul_comm]
end Pan
