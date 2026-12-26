/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleError

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def chebT : ℕ → ℂ → ℂ
  | 0, _ => 1
  | 1, z => z
  | n+2, z => 2*z*chebT (n+1) z - chebT n z

theorem diff_basis (n : ℕ) : Differentiable ℂ (chebT n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact differentiable_const _
  | one => exact differentiable_id
  | more n h1 h2 =>
    exact (((differentiable_const _).mul differentiable_id).mul h2).sub h1

theorem basis_size {z : ℂ} (hz : ‖z‖ ≤ 3.5) (n : ℕ) :
    ‖chebT n z‖ ≤ 7.2^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebT]
  | one => rw [chebT,pow_one];linarith
  | more n h1 h2 =>
    rw [chebT]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
    have h3 := mul_le_mul (show 2*‖z‖ ≤ 7 by linarith) h2 (norm_nonneg _) (by norm_num)
    apply (add_le_add h3 h1).trans
    rw [pow_succ,pow_succ,pow_succ]
    linarith only [show (0:ℝ) ≤ 7.2^n by positivity]

theorem cos_rec (x : ℝ) (n : ℕ) :
    2*Real.cos x * Real.cos (((n+1:ℕ):ℝ)*x) - Real.cos ((n:ℝ)*x) =
      Real.cos (((n+2:ℕ):ℝ)*x) := by
  let a := (((n+1:ℕ):ℝ)*x)
  rw [show (n:ℝ)*x = a-x by unfold a;push_cast;ring,
    show ((n+2:ℕ):ℝ)*x=a+x by unfold a;push_cast;ring, Real.cos_add,Real.cos_sub]
  change 2*Real.cos x*Real.cos a - _ = _
  ring

theorem classical_basis (hx : x ∈ Icc (-1:ℝ) 1) (n : ℕ) :
    chebT n x = (Real.cos ((n:ℝ)*Real.arccos x):ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebT]
  | one => simp [chebT,Real.cos_arccos hx.1 hx.2]
  | more n h1 h2 =>
    rw [chebT,h1,h2,← cos_rec,Real.cos_arccos hx.1 hx.2]
    push_cast
    rfl

end Wits.Gaussian.Reference.Rule
