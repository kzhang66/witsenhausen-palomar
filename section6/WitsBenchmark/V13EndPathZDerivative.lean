/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKLiteral

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


def auxT : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | n+2, z => 2*z*auxT (n+1) z-auxT n z

theorem aux_step (n : ℕ) (z : ℝ) :
    auxT (n+2) z = 2*z*auxT (n+1) z-auxT n z := by rw [auxT]

theorem aux_link (n : ℕ) (z : ℝ) :
    auxT (n+2) z = 2*cheb (n+1) z+auxT n z := by
  induction n using Nat.twoStepInduction with
  | zero => simp [auxT,cheb]
  | one => simp [auxT,cheb];ring
  | more n ih ik =>
    rw [aux_step (n+2),recur (n+1),ik,ih]
    linarith only [aux_step n z,ih]

theorem derivative_cheb (n : ℕ) (z : ℝ) :
    HasDerivAt (cheb n) ((n:ℝ)*auxT n z) z := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [auxT] using (show HasDerivAt (cheb 0) 0 z from hasDerivAt_const z 1)
  | one => simpa [auxT] using (show HasDerivAt (cheb 1) 1 z from hasDerivAt_id' z)
  | more n ih ik =>
    convert ((((hasDerivAt_id' z).const_mul 2).mul ik).sub ih) using 1
    · rfl
    push_cast
    linear_combination ((n:ℝ)+1)*aux_step n z + aux_link n z

theorem aux_bound (n : ℕ) {z R : ℝ} (hr : 1 ≤ R)
    (hb : ∀ k, k ≤ n → |cheb k z| ≤ R) :
    |auxT n z| ≤ (n:ℝ)*R := by
  induction n using Nat.twoStepInduction with
  | zero => simp [auxT]
  | one => simpa [auxT] using hr
  | more n ih _ =>
    rw [aux_link]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    push_cast
    linarith only [ih (fun k hk => hb k (by omega)),hb (n+1) (by omega)]

end Wits.Gaussian.V13.FixedPath
