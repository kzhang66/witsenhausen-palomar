/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKOutside_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Ellipse

def discrepancy (x w : Fin 48 → ℝ) (f : ℝ → ℝ) :=
  (∑ j, w j*f (x j)) - ∫ z in (-1:ℝ)..1, f z

structure Rule (x w : Fin 48 → ℝ) : Prop where
  positions : ∀ j, |x j| ≤ 1
  total : ∑ j, |w j| ≤ 2.01
  moments : ∀ k : ℕ, k < 96 → |discrepancy x w (fun z => z^k)| < 1/10^76

variable {x w : Fin 48 → ℝ}

theorem linear_comb (a : ℕ → ℝ) (N : ℕ)
    {f : ℕ → ℝ → ℝ} (hc : ∀ k, Continuous (f k)) :
    discrepancy x w (fun z => ∑ k ∈ Finset.range N, a k * f k z) =
      ∑ k ∈ Finset.range N, a k * discrepancy x w (f k) := by
  have hi (k) (_ : k ∈ Finset.range N) :
      IntervalIntegrable (fun z => a k*f k z) volume (-1:ℝ) 1 :=
    (continuous_const.mul (hc k)).intervalIntegrable _ _
  unfold discrepancy
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,intervalIntegral.integral_finsetSum hi,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_sub,intervalIntegral.integral_const_mul,Finset.mul_sum]
  simp only [mul_left_comm _ (a k)]

theorem basis_error (h : Rule x w) {n : ℕ} (hn : n < 96) :
    |discrepancy x w (cheb n)| ≤ growth^n*(1/10^76) := by
  obtain ⟨a,ha,hb⟩ := monomials n
  rw [funext ha,linear_comb a (n+1) (f:=fun k z => z^k) (fun k => by fun_prop)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by norm_num))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.moments k (by
    have := Finset.mem_range.mp hk
    omega)).le (abs_nonneg _)

theorem discrepancy_sub {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1:ℝ) 1)
    (hg : IntervalIntegrable g volume (-1:ℝ) 1) :
    discrepancy x w (fun z => f z - g z) = discrepancy x w f - discrepancy x w g := by
  unfold discrepancy
  simp only [mul_sub,Finset.sum_sub_distrib,intervalIntegral.integral_sub hf hg]
  ring

theorem discrepancy_abs (h : Rule x w) {f : ℝ → ℝ} {b : ℝ}
    (hf : ∀ z, |z| ≤ 1 → |f z| ≤ b) :
    |discrepancy x w f| ≤ 4.01*b := by
  have hb := (abs_nonneg (f 0)).trans (hf 0 (by norm_num))
  have hi : |∫ z in (-1:ℝ)..1, f z| ≤ b*2 := by
    rw [←Real.norm_eq_abs,show (2:ℝ) = |(1:ℝ) - -1| by norm_num]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro z hz
    rw [Real.norm_eq_abs]
    refine hf z ?_
    rw [abs_le,←Set.mem_Icc,←uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact uIoc_subset_uIcc hz
  have hs : |∑ j, w j*f (x j)| ≤ 2.01*b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.total hb)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf _ (h.positions j)) (abs_nonneg _)
  exact (abs_sub _ _).trans (by linarith only [hi,hs])

end Ellipse

end Wits.Gaussian.V14.Phase
