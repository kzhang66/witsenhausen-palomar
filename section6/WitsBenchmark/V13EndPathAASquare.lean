/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAARecursion
public import WitsBenchmark.V13EndPathYGaussianTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

def phaseSquare (j : ℤ) : ℕ → ℤ
  | 0 => j
  | k+1 => prod430 (phaseSquare j k) (phaseSquare j k)
def expa430 (x : ℝ) := phaseSquare (phaseStage (sf430 (x/1024)) 82) 10

theorem square_bound {j : ℤ} (hj : val430 j ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (he : |val430 j-x| ≤ 4*eps430) (k : ℕ) :
    val430 (phaseSquare j k) ∈ Icc (0:ℝ) 1 ∧
    |val430 (phaseSquare j k)-x^(2^k:ℕ)| ≤ (5*(2:ℝ)^k-1)*eps430 := by
  induction k with
  | zero => norm_num [phaseSquare,hj,he]
  | succ k ih =>
    have hp : x^(2^k:ℕ) ∈ Icc (0:ℝ) 1 := ⟨pow_nonneg hx.1 _,pow_le_one₀ hx.1 hx.2⟩
    obtain ⟨hv,hg⟩ := prod430_bound ih.1 ih.1 (x^(2^k:ℕ)) hp
    rw [phaseSquare,pow_succ (2:ℕ),pow_mul,pow_two]
    refine ⟨hv,hg.trans ?_⟩
    rw [pow_succ]
    linarith only [ih.2]

theorem expa_check (hx : x ∈ Icc (-100:ℝ) 0) :
    val430 (expa430 x) ∈ Icc (0:ℝ) 1 ∧
    |val430 (expa430 x)-Real.exp x| ≤ 5119*eps430 := by
  have hr := rounded_horner hx
  have he : Real.exp (x/1024) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith [hx.2])⟩
  have ht := square_bound hr.1 he hr.2 10
  rw [←phase_power,show (5*(2:ℝ)^10-1)=5119 by norm_num] at ht
  exact ht

set_option exponentiation.threshold 1000 in
theorem phase_exp_error (hx : x ∈ Icc (-100:ℝ) 0) :
    |val430 (expa430 x)-Real.exp x| < 10^5/(d430:ℝ) := by
  refine (expa_check hx).2.trans_lt ?_
  norm_num [eps430,d430]

end Wits.Gaussian.V13.FixedPath
