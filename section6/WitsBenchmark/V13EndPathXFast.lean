/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXCoefficients

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}


def lterm (k m j : ℕ) := absLeg k j*(legBase/(j+m+1))
def addTerms (k m : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => addTerms k m j + (-1:ℤ)^j*(lterm k m j:ℤ)

theorem addTerms_sum (k m n : ℕ) :
    addTerms k m n =
      ∑ j ∈ Finset.range n, legZ k j*(↑(legBase/(j+m+1)):ℤ) := by
  induction n with
  | zero => simp [addTerms]
  | succ j ih =>
    rw [addTerms,Finset.sum_range_succ,ih,legZ,lterm,Nat.cast_mul,mul_assoc]

def normTest (k : ℕ) : Prop :=
  (2*(k:ℤ)+1)*legZ k k*addTerms k k (k+1) = (legBase:ℤ) ∧
    (∀ j : Fin k, addTerms k j.val (k+1) = 0)

instance (k : ℕ) : Decidable (normTest k) := by unfold normTest;infer_instance

theorem expand_test {k : ℕ} (ht : normTest k) :
    (2*(k:ℤ)+1)*legZ k k*momentZ k k = (legBase:ℤ) ∧
    (∀ j : Fin k, momentZ k j.val = 0) := by
  simpa only [normTest,addTerms_sum,momentZ] using ht

end Wits.Gaussian.V13.FixedPath
