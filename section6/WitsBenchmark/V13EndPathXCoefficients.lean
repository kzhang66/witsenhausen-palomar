/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZRemainder

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}


set_option maxRecDepth 60000
set_option maxHeartbeats 170000000
set_option Elab.async false

def absLeg (k j : ℕ) : ℕ :=
  if j ≤ k then (k+j).factorial / (j.factorial^2*(k-j).factorial) else 0
def legZ (k j : ℕ) : ℤ := (-1:ℤ)^j*(absLeg k j:ℤ)
def legBase : ℕ := Nat.factorial 91
def momentZ (k m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k+1), legZ k j*(↑(legBase/(j+m+1)):ℤ)

theorem leg_data : ∀ k : Fin 46, legZ k.val 0 = 1 ∧
    (∀ j : Fin (k.val+1), absLeg k.val j.val*j.val.factorial ≤
      (k.val*(k.val+1))^j.val) ∧
    (∀ j : Fin 46, (legBase/(k.val+j.val+1))*(k.val+j.val+1) = legBase) := by
  decide +kernel

end Wits.Gaussian.V13.FixedPath
