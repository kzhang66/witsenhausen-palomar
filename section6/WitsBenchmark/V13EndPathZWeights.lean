/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZComplexT_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {z τ : ℂ} {r : ℕ}

def majT (r k : ℕ) := (2*r+1)^k
def majD (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k+2 => 2*majT r (k+1)+2*r*majD r (k+1)+majD r k
def majS (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | k+2 => 4*majD r (k+1)+2*r*majS r (k+1)+majS r k

theorem T_major (hr : ‖z‖ ≤ r) (k : ℕ) : ‖Tdisk k z‖ ≤ (majT r k:ℝ) := by
  unfold majT
  push_cast
  apply Tweight (by simp)
  nlinarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) r)]

theorem plus_norm {a b c : ℂ} {A B C : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B)
    (hc : ‖c‖ ≤ C) : ‖a+b-c‖ ≤ A+B+C :=
  (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)

theorem D_major (hr : ‖z‖ ≤ r) (k : ℕ) : ‖Ddisk k z‖ ≤ (majD r k:ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Ddisk,majD]
  | one => simp [Ddisk,majD]
  | more n ha hb =>
    rw [Ddisk,majD]
    push_cast
    refine plus_norm ?_ ?_ ha
    · rw [norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
      exact mul_le_mul_of_nonneg_left (T_major hr _) (by norm_num)
    · rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hb
        (norm_nonneg _) (by positivity)

theorem S_major (hr : ‖z‖ ≤ r) (k : ℕ) : ‖Sdisk k z‖ ≤ (majS r k:ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Sdisk,majS]
  | one => simp [Sdisk,majS]
  | more n ha hb =>
    rw [Sdisk,majS]
    push_cast
    refine plus_norm ?_ ?_ ha
    · rw [norm_mul,show ‖(4:ℂ)‖ = (4:ℝ) by norm_num]
      exact mul_le_mul_of_nonneg_left (D_major hr _) (by norm_num)
    · rw [norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num)) hb
        (norm_nonneg _) (by positivity)

end Wits.Gaussian.V13.FixedPath
