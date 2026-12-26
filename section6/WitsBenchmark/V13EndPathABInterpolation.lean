/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABValues_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def V7 : Matrix (Fin 7) (Fin 7) ℝ := fun i j => sample7 i^j.val
def W7 : Matrix (Fin 7) (Fin 7) ℝ := inverse7

theorem seven_inverse : W7*V7 = 1 ∧ V7*W7 = 1 := by
  have hh : W7*V7 = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact inverse_formula _ _
  exact ⟨hh,mul_eq_one_comm.mp hh⟩

theorem exact_interpolation (y : Fin 7 → ℝ) (i : Fin 7) :
    poly7 (solve7 y) (sample7 i) = y i := by
  have hh : V7.mulVec (W7.mulVec y) = y := by
    rw [Matrix.mulVec_mulVec,seven_inverse.2,Matrix.one_mulVec]
  refine Eq.trans ?_ (congrFun hh i)
  change (∑ j, solve7 y j * (sample7 i)^j.val) = ∑ j, (sample7 i)^j.val * solve7 y j
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_comm _ _

theorem solve7_stability (he : 0 ≤ e) (hy : ∀ j, |y j-poly7 p (sample7 j)| ≤ e)
    (i : Fin 7) : |solve7 y i-p i| ≤ 150*e := by
  have hh := congrFun (retrieve7 p) i
  change solve7 _ i = p i at hh
  rw [←hh,solve7,solve7,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (inverse_bound i).le he)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (hy _) (abs_nonneg _)

theorem poly7_control (hp : ∀ j, |p j-q j| ≤ e) (hr : |r| ≤ 1) :
    |poly7 p r-poly7 q r| ≤ 7*e := by
  rw [poly7,poly7,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b:=∑ _ : Fin 7, e) ?_ (by simp))
  refine Finset.sum_le_sum fun j _ => ?_
  rw [←sub_mul,abs_mul,abs_pow]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hr)).trans (hp _)

end Wits.Gaussian.V13.FixedPath
