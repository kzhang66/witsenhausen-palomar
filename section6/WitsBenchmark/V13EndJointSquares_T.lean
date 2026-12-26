/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndJointExponent

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Wits.Gaussian.V13.EqualMix
open Parameters V11
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
variable {p : Parameters} {A B g : ℝ → ℝ} {a b y : ℝ}

open Real (exp)

def bounds (w : ℕ) : ℕ → ℕ × ℕ
  | 0 => (U-w,up (U*U) (U+w))
  | n+1 => let r := bounds w n; (sqDown r.1, sqUp r.2)

theorem start {w : ℕ} (hw : w < U) :
    ((bounds w 0).1:ℝ)/U ≤ exp (-((w:ℝ)/U)) ∧
    exp (-((w:ℝ)/U)) ≤ ((bounds w 0).2:ℝ)/U := by
  obtain ⟨h₁,h₂⟩ := exp_base (show 0 ≤ (w:ℝ)/U from div_nonneg (by positivity) uR.le)
  have hu := uR
  have hv := up_le (U*U) (show 0 < U+w from Nat.add_pos_left upos w)
  rw [Nat.cast_mul,Nat.cast_add] at hv
  simp only [bounds,Nat.cast_sub hw.le]
  refine ⟨le_trans (le_of_eq ?_) h₁,h₂.trans (le_trans (le_of_eq ?_)
    (div_le_div_of_nonneg_right hv hu.le))⟩
  · field_simp
  · rw [←one_div]
    field_simp

theorem squares {w : ℕ} (hw : w < U) (n : ℕ) :
    ((bounds w n).1:ℝ)/U ≤ exp (2^n*(-((w:ℝ)/U))) ∧
    exp (2^n*(-((w:ℝ)/U))) ≤ ((bounds w n).2:ℝ)/U := by
  induction n with
  | zero => simpa using start hw
  | succ n ih =>
    rw [show (2:ℝ)^(n+1)*(-((w:ℝ)/U)) = 2^n*(-((w:ℝ)/U))+2^n*(-((w:ℝ)/U)) by ring,
      Real.exp_add,←sq]
    exact round_square ih.1 ih.2

def arg (r : ℕ) := r*r*2^29
def gaussian (r : ℕ) := bounds (arg r) 30

end Wits.Gaussian.V13.EqualMix

