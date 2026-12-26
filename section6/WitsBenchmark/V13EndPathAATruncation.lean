/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAAEscape

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Wits.Gaussian.V13.Discrete
variable {F : ℂ → ℂ} {A B D M W : ℝ}

variable {q : Bool} {u : ℝ}

def realLine135 (F : ℂ → ℂ) (k : ℤ) := (135:ℂ)⁻¹ * F (grid135 k)

theorem line_sum135 (h : Band F A B D) :
    HasSum (realLine135 F) (periodicSum F 135 0) := by
  have hs := (grid_series h (by norm_num : (0:ℝ)<135) 0).hasSum
  unfold periodicSum
  simpa only [zero_add,Discrete.scale,Complex.ofReal_ofNat,realLine135,grid135] using! hs

theorem omitted135 (h : Band F A B D)
    (hd : ∀ k : ℤ, k ∉ retained135 →
      ‖F (grid135 k)‖ ≤ (500000*(0.4/10^48))*twoSided60 (grid135 k)) :
    ‖periodicSum F 135 0-(∑ k ∈ retained135, realLine135 F k)‖ < 1/10^42 := by
  have hh := (line_sum135 h).sub (finite_sum135 (realLine135 F))
  have he := lattice135_sum.mul_left ((500000*(0.4/10^48))/135)
  refine lt_of_le_of_lt (hh.norm_le_of_bounded he ?_) (by norm_num)
  intro k
  by_cases hk : k ∈ retained135
  · rw [if_pos hk,sub_self,norm_zero]
    exact mul_nonneg (by norm_num) (lattice_nonneg _)
  rw [if_neg hk,sub_zero,realLine135,norm_mul,norm_inv,Complex.norm_ofNat]
  have ht := (hd k hk).trans (mul_le_mul_of_nonneg_left (both135_tail k) (by norm_num))
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : 0 ≤ (135:ℝ)⁻¹)).trans
    (le_of_eq (by ring))

theorem finite_real135 (f : ℝ → ℝ) (hf : ∀ y : ℝ, F y = (f y:ℂ)) :
    ∑ k ∈ retained135, realLine135 F k = (((∑ k ∈ retained135, f (grid135 k))/135:ℝ):ℂ) := by
  rw [Complex.ofReal_div,Complex.ofReal_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [realLine135,hf,Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]

end Wits.Gaussian.V13.FixedPath
