/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPressCheck_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
variable {p : Parameters} {i j k n X Y I : ℕ}

theorem press_one (hi : i ∈ Icc (40:ℕ) 113) (hj : j ∈ Icc (60:ℕ) 167) :
    0 < pressWidth i j ∧
    (i < 113 → phaseShift i j ≤ phaseShift (i+1) j) ∧
    (j < 167 → phaseShift i (j+1) ≤ phaseShift i j) := by
  obtain ⟨h₁,h₂⟩ := hi
  obtain ⟨h₃,h₄⟩ := hj
  have ht : pressLine (40+(i-40)) = true := inspect_spec (fun i => pressLine (40+i)) press_lines (show i-40 < 74 by omega)
  rw [Nat.add_sub_of_le h₁] at ht
  have h : pressOne i (60+(j-60)) = true := inspect_spec (fun j => pressOne i (60+j)) ht (show j-60 < 108 by omega)
  rw [Nat.add_sub_of_le h₃,pressOne,decide_eq_true_eq] at h
  exact h

end Wits.Gaussian.V14.Geo
