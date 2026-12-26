/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracIntFactor

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 7000
variable {s N i j k : ℕ}

theorem cell_rises (A B D f : ℕ) (h : j ≤ k) : cell A B D j f ≤ cell A B D k f := by
  have hj := Nat.mul_le_mul h h
  by_cases hd : A*(j*j)+D*D*B=0
  · rw [cell,hd,Nat.div_zero];exact Nat.zero_le _
  have h1 : 0 < A*(j*j)+D*D*B := Nat.pos_of_ne_zero hd
  have h2 := h1.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left A hj) _)
  have h3 : unit*f*(j*j)*(A*(k*k)+D*D*B) ≤ unit*f*(k*k)*(A*(j*j)+D*D*B) := by
    rw [mul_add (unit*f*(j*j)),mul_add (unit*f*(k*k))]
    exact Nat.add_le_add (le_of_eq (by ring)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj))
  rw [cell,cell,Nat.le_div_iff_mul_le h2]
  apply Nat.le_of_mul_le_mul_right _ h1
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans h3

theorem value_rises (s N d : ℕ) (u : Bool) (f : ℕ → ℕ) (h : j ≤ k) :
    value u s d j N f ≤ value u s d k N f := by
  apply Finset.sum_le_sum
  intro i _
  exact cell_rises _ _ _ _ h

theorem intGrid_rises (s : ℕ) : Monotone (intGrid s) := by
  intro j k h
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (value_rises _ _ _ _ _ h))

end Wits.Gaussian.Local.Table
