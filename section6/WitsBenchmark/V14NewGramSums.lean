/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewGramHarmonic

@[expose] public section

open Set Real Finset
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def pairInv (a : ℝ) (i : ℕ) := 1 / ((i:ℝ)+a) + 1 / ((i:ℝ)+1-a)
def oddTerm (i : ℕ) : ℝ := 2*(i:ℝ)+1

private theorem pair_recip {a x : ℝ} (h : a ∈ Ioo (0:ℝ) 1) (hx : 0 < x) :
    1/(x+a)+1/(x+1-a) ≤ 1/x + 1/(x+1) := by
  have p : 0 < x+a := add_pos hx h.1
  have q : 0 < x+1-a := by linarith [h.2]
  field_simp
  linarith only [mul_nonneg (mul_nonneg h.1.le (sub_nonneg.mpr h.2.le))
    (show 0 ≤ 2*x+1 by positivity)]

theorem reciprocal_sum {a : ℝ} (h : a ∈ Ioo (0:ℝ) 1) {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ range n, pairInv a i ≤ 1/a + 1/(1-a) + (2*H n-1-1/n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n.eq_zero_or_pos with e|p
    · subst n; simp [pairInv,H]; norm_num
    have t : pairInv a n ≤ 1/(n:ℝ)+1/((n:ℝ)+1) := pair_recip h (by positivity)
    have u : H (n+1) = H n + 1/((n:ℝ)+1) := by rw [H,H,sum_range_succ]
    rw [sum_range_succ,u,Nat.cast_succ]
    linarith only [t,ih p]

theorem odd_total (n : ℕ) : ∑ i ∈ range n, oddTerm i = (n:ℝ)^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,oddTerm,Nat.cast_succ]; ring

theorem odd_cubes (n : ℕ) :
    ∑ i ∈ range n, (oddTerm i)^3 = (n:ℝ)^2 * (2*(n:ℝ)^2-1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,oddTerm,Nat.cast_succ]; ring

theorem cubic_pair (a : ℝ) (i : ℕ) :
    (oddTerm i)^3/4 ≤ ((i:ℝ)+a)^3 + ((i:ℝ)+1-a)^3 := by
  unfold oddTerm
  linarith only [mul_nonneg (show (0:ℝ) ≤ 2*i+1 by positivity) (sq_nonneg (2*a-1))]

theorem leading {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ (2*H n - 1 - 1/n)/π - π/12 - π^3/1440*(1-1/(2*(n:ℝ)^2)) := by
  have H2 : (1.5:ℝ) ≤ H n := by
    have eq : H 2 = 1.5 := by norm_num [H,sum_range_succ]
    rw [←eq]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => by positivity)
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hi : 1/(n:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h2
  have b : (1.5:ℝ)/3.15 ≤ (2*H n-1-1/n)/π :=
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1.5) pi_pos pi_lt_d2.le).trans
      (div_le_div_of_nonneg_right (by linarith only [H2,hi]) pi_pos.le)
  have q : π^3/1440*(1-1/(2*(n:ℝ)^2)) ≤ 3.15^3/1440 := by
    apply le_trans (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ π^3/1440)
      (sub_le_self (1:ℝ) (show 0 ≤ 1/(2*(n:ℝ)^2) by positivity)))
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 3) (by norm_num)
  linarith only [b,q,pi_lt_d2]
end Wits.Gaussian.V14.Interpolation
