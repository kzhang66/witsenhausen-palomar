/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BpSpec

@[expose] public section

/-! The table against `c * exp (-t²/2) * exp (t d)`: real bounds of the digits. Scale `2^224`. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
namespace Bp
open Finset
theorem fdiv (a : ℕ) {b : ℕ} (hb : 0 < b) : (a:ℝ)/b-1 ≤ ((a/b:ℕ):ℝ) ∧ ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  refine ⟨?_,Nat.cast_div_le⟩
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h : (a:ℝ) < b*((a/b:ℕ):ℝ)+b := by exact_mod_cast Nat.lt_mul_div_succ a hb
  rw [sub_le_iff_le_add,div_le_iff₀ hb']
  nlinarith
/-- partial exponential sums starting at `m` -/
noncomputable def Ex (x : ℝ) : ℕ → ℕ → ℝ | _,0 => 0 | m,n+1 => 1+x/(m+1)*Ex x (m+1) n
theorem Ex_closed (x : ℝ) (m n : ℕ) : Ex x m n = ∑ s ∈ range n, x^s*(m.factorial/(m+s).factorial) := by
  induction n generalizing m with
  | zero => simp [Ex]
  | succ n ih =>
    have hm : (m.factorial:ℝ) ≠ 0 := by positivity
    rw [Ex,ih,sum_range_succ',mul_sum,add_comm,add_zero,pow_zero,one_mul,div_self hm]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [show m+(s+1) = m+1+s by ring,Nat.factorial_succ m]
    push_cast
    have : (m:ℝ)+1 ≠ 0 := by positivity
    field_simp
    (try ring)
theorem Ex_zero (x : ℝ) (n : ℕ) : Ex x 0 n = ∑ s ∈ range n, x^s/s.factorial := by
  rw [Ex_closed]
  refine sum_congr rfl fun s _ => ?_
  rw [Nat.factorial_zero,zero_add,Nat.cast_one,mul_one_div]
theorem Ex_nonneg {x : ℝ} (hx : 0 ≤ x) (m n : ℕ) : 0 ≤ Ex x m n := by
  rw [Ex_closed]
  exact sum_nonneg fun s _ => by positivity
theorem Ex_le {x : ℝ} (hx : 0 ≤ x) (m n : ℕ) : Ex x m n ≤ Real.exp x := by
  rw [Ex_closed]
  refine (sum_le_sum fun s _ => ?_).trans (Real.sum_le_exp_of_nonneg hx n)
  rw [div_eq_mul_one_div (x^s)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add m s)
theorem exp_tail {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : Real.exp x-∑ s ∈ range n, x^s/s.factorial ≤ x^n/n.factorial*Real.exp x := by
  have h (N : ℕ) : (∑ s ∈ range (n+N), x^s/s.factorial)-∑ s ∈ range n, x^s/s.factorial ≤ x^n/n.factorial*Real.exp x := by
    rw [sum_range_add,add_sub_cancel_left]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Ex_le hx n N) (by positivity))
    rw [Ex_closed,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have : (n.factorial:ℝ) ≠ 0 := by positivity
    field_simp
    (try ring)
  have ht : Filter.Tendsto (fun N => ∑ s ∈ range (n+N), x^s/s.factorial) Filter.atTop (nhds (Real.exp x)) := by
    have h1 : HasSum (fun s : ℕ => x^s/s.factorial) (Real.exp x) := by
      rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial x).hasSum
    exact (h1.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat n |>.congr fun N => add_comm N n)
  exact le_of_tendsto (ht.sub_const _) (Filter.Eventually.of_forall h)
/-! ### Digits of the table -/
theorem pr_step (p j r : ℕ) : (pr p j r:ℝ)*((j:ℝ)/135)/(r+1)-1 ≤ pr p j (r+1) ∧ (pr p j (r+1):ℝ) ≤ (pr p j r:ℝ)*((j:ℝ)/135)/(r+1) := by
  have h := fdiv (pr p j r*j) (b:=135*(r+1)) (by positivity)
  have e : (((pr p j r*j:ℕ):ℝ)/((135*(r+1):ℕ):ℝ)) = (pr p j r:ℝ)*((j:ℝ)/135)/(r+1) := by
    push_cast
    field_simp
  rw [e] at h
  exact h
theorem pr_le (p j r : ℕ) : (pr p j r:ℝ) ≤ p*(((j:ℝ)/135)^r/r.factorial) := by
  induction r with
  | zero => simp [pr]
  | succ r ih =>
    refine (pr_step p j r).2.trans ?_
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans (le_of_eq ?_)
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    (try ring)
theorem pr_sum (p j : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (n m : ℕ) :
    ∑ r ∈ range n, (pr p j (m+r):ℝ)*d^r ≤ pr p j m*Ex ((j:ℝ)/135*d) m n ∧
    pr p j m*Ex ((j:ℝ)/135*d) m n-(∑ r ∈ range n, (pr p j (m+r):ℝ)*d^r) ≤ Real.exp ((j:ℝ)/135*d)*∑ r ∈ range n, d^r := by
  have ht : (0:ℝ) ≤ (j:ℝ)/135*d := by positivity
  induction n generalizing m with
  | zero => simp [Ex]
  | succ n ih =>
    obtain ⟨h1,h2⟩ := ih (m+1)
    obtain ⟨s1,s2⟩ := pr_step p j m
    set E := Ex ((j:ℝ)/135*d) (m+1) n with hE
    have he0 : 0 ≤ E := Ex_nonneg ht _ _
    have he1 : E ≤ Real.exp ((j:ℝ)/135*d) := Ex_le ht _ _
    have e : ∑ r ∈ range (n+1), (pr p j (m+r):ℝ)*d^r = pr p j m+d*∑ r ∈ range n, (pr p j (m+1+r):ℝ)*d^r := by
      rw [sum_range_succ',mul_sum,add_zero,pow_zero,mul_one,add_comm]
      congr 1
      exact sum_congr rfl fun r _ => by rw [show m+(r+1) = m+1+r by ring];ring
    have e2 : ∑ r ∈ range (n+1), d^r = 1+d*∑ r ∈ range n, d^r := by
      rw [sum_range_succ',mul_sum,pow_zero,add_comm]
      congr 1
      exact sum_congr rfl fun r _ => by ring
    rw [e,e2,Ex,←hE]
    set P := ∑ r ∈ range n, (pr p j (m+1+r):ℝ)*d^r
    set Q := ∑ r ∈ range n, d^r
    have k : (pr p j m:ℝ)*(1+(j:ℝ)/135*d/(m+1)*E) = pr p j m+d*((pr p j m:ℝ)*((j:ℝ)/135)/(m+1)*E) := by ring
    rw [k]
    have a1 := mul_le_mul_of_nonneg_right s1 he0
    have a2 := mul_le_mul_of_nonneg_right s2 he0
    constructor
    · have := mul_le_mul_of_nonneg_left (h1.trans a2) hd
      linarith
    · have h3 : (pr p j m:ℝ)*((j:ℝ)/135)/(m+1)*E-P ≤ E+Real.exp ((j:ℝ)/135*d)*Q := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hd
      have h5 : d*E ≤ Real.exp ((j:ℝ)/135*d) := (mul_le_of_le_one_left he0 hd1).trans he1
      linarith
end Bp
