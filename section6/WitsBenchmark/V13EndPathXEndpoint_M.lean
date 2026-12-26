/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathXShift

@[expose] public section

/-! ### V13EndPathXEndpoint -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}


theorem abs_leg_coef (k j : ℕ) : |(legZ k j:ℝ)| = (absLeg k j:ℝ) := by
  unfold legZ
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
    abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (absLeg k j))]

theorem leg_factorial {j : ℕ} (hk : k < 46) (hj : j ≤ k) : 
    (absLeg k j:ℝ) ≤ ((k:ℝ)*(k+1))^j/(j.factorial:ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos j : (0:ℝ)<j.factorial)]
  exact_mod_cast (leg_data ⟨k,hk⟩).2.1 ⟨j,Nat.lt_succ_of_le hj⟩

theorem endpoint_growth (hk : k < 46) {b : ℝ} (hb : 0 ≤ b) (hx : |x-1| ≤ b) :
    |legP k x| ≤ Real.exp ((k:ℝ)*(k+1)*b/2) := by
  have ht : |coordT x| ≤ b/2 := by
    rw [show coordT x = -(x-1)/2 by unfold coordT;ring,abs_div,abs_neg,abs_of_pos
      (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right hx (by norm_num)
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by positivity) (k+1))
  refine le_trans (by simpa only [Real.norm_eq_abs] using! norm_sum_le (Finset.range (k+1)) (fun j => (legZ k j:ℝ)*coordT x^j)) ?_
  refine Finset.sum_le_sum fun j hj => ?_
  rw [abs_mul,abs_pow,abs_leg_coef]
  refine (mul_le_mul (leg_factorial hk (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    (pow_le_pow_left₀ (abs_nonneg _) ht j) (by positivity) (by positivity)).trans_eq ?_
  rw [div_mul_eq_mul_div,←mul_pow,←mul_div_assoc]

theorem leg_square_upper (hk : k < 46) (hx : |x-1| ≤ 0.00061) :
    legP k x^2 ≤ Real.exp (45*46*0.00061) := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (endpoint_growth hk (by norm_num) hx) 2
  rw [sq_abs,pow_two (Real.exp _),←Real.exp_add] at he
  have hk' : (k:ℝ) ≤ 45 := by exact_mod_cast (show k ≤ 45 by omega)
  refine he.trans (Real.exp_le_exp.mpr ?_)
  nlinarith [(Nat.cast_nonneg (α:=ℝ) k)]

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathXPair -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}


def scalarW (f g : ℝ → ℝ) := ∫ x in (-1:ℝ)..1, f x*g x
def seriesW (f : ℕ → ℝ → ℝ) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range n, a j*f j x
def shifted (k : ℕ) (x : ℝ) := coordT x ^ k

theorem continuous_shifted (k : ℕ) : Continuous (shifted k) := by
  unfold shifted coordT;fun_prop

theorem scalar_swap (f g : ℝ → ℝ) : scalarW f g = scalarW g f := by
  unfold scalarW
  simp only [mul_comm]

theorem series_scalar {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ k, Continuous (f k))
    (hg : Continuous g) (a : ℕ → ℝ) (n : ℕ) :
    scalarW g (seriesW f a n) = ∑ j ∈ Finset.range n, a j*scalarW g (f j) := by
  have hi (j : ℕ) (_ : j ∈ Finset.range n) :
      IntervalIntegrable (fun x => g x*(a j*f j x)) volume (-1:ℝ) 1 :=
    (hg.mul (continuous_const.mul (hf j))).intervalIntegrable _ _
  unfold scalarW seriesW
  simp only [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [←intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr ?_
  intro x _
  exact mul_left_comm _ _ _

theorem legendre_scalar {g : ℝ → ℝ} (hg : Continuous g) (k : ℕ) :
    scalarW g (legP k) = ∑ j ∈ Finset.range (k+1), (legZ k j:ℝ)*scalarW g (shifted j) :=
  series_scalar continuous_shifted hg (fun j => (legZ k j:ℝ)) (k+1)

theorem leg_leading (hk : k < 46) : (legZ k k:ℝ) ≠ 0 := by
  have hh : 0 < absLeg k k := by
    have he : ∀ j : Fin 46, 0 < absLeg j.val j.val := by decide +kernel
    exact he ⟨k,hk⟩
  unfold legZ
  push_cast
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

end Wits.Gaussian.V13.FixedPath
end
end
