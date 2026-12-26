/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterMassLaw
public import WitsBenchmark.V14OuterMass13
public import WitsBenchmark.BWOuterCheck13
public import WitsBenchmark.V14OuterEndpoints

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Thirteen

variable {c : Cut → ℝ} {p : Parameters}

def laws (p : Parameters) (c : Cut → ℝ) (i : Cell) := cellLaw p (c i.castSucc) (c i.succ)
instance (p : Parameters) (c : Cut → ℝ) (i : Cell) : IsFiniteMeasure (laws p c i) := by
  unfold laws;infer_instance

theorem separated_cuts : ∀ i : Cell, top i.castSucc + 3000 < bottom i.succ := by decide +kernel

theorem cell_length (hc : Cuts c) (i : Cell) : 3 < c i.succ - c i.castSucc := by
  have h₀ := (hc i.castSucc).2
  have h₁ := (hc i.succ).1
  have h₂ := (Int.cast_lt (R:=ℝ)).mpr (separated_cuts i)
  push_cast at h₂
  unfold coord at h₀ h₁
  linarith only [h₀,h₁,h₂]

theorem weights_bounds (hp : p.σ = 5) (hc : Cuts c) (i : Cell) :
    massUnit p * (lower i:ℝ) ≤ weights (laws p c) i ∧
    weights (laws p c) i ≤ massUnit p * (upper i:ℝ) := by
  unfold weights laws
  rw [cell_mass hp (by linarith [cell_length hc i])]
  exact ⟨mul_le_mul_of_nonneg_left (sizes hc i).1 (massUnit_pos p).le,
    mul_le_mul_of_nonneg_left (sizes hc i).2 (massUnit_pos p).le⟩

theorem positive (hp : p.σ = 5) (hc : Cuts c) (i : Cell) : laws p c i ≠ 0 := by
  have hl : 0 < (lower i:ℝ) := by exact_mod_cast (bounds i).1
  have hh := (mul_pos (massUnit_pos p) hl).trans_le (weights_bounds hp hc i).1
  intro hz
  unfold weights at hh
  rw [hz] at hh
  simp at hh

def shortRatio (p : Parameters) (c : Cut → ℝ) (b : Cell → Bool) : Prop :=
  ∀ i j, last i j = true → b i = false → weights (laws p c) j / weights (laws p c) i ≤ 280100

theorem covered {b : Cell → Bool} (hp : p.σ = 5) (hc : Cuts c) (hr : shortRatio p c b) (i : Cell) :
    Covers (design b) (weights (laws p c)) i := by
  intro j _
  simp only [design]
  split
  · next h =>
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    simpa using hr i j h.1 h.2
  · exact ratio (massUnit_pos p) (by positivity) (by exact_mod_cast (bounds i).1)
      (weights_bounds hp hc j).2 (weights_bounds hp hc i).1

theorem all_tables {b : Cell → Bool} (hp : p.σ = 5) (hc : Cuts c) (hr : shortRatio p c b)
    (i : Cell) : Table (weights (laws p c)) (design b).D (design b).W i :=
  table b (covered hp hc hr) i

end Rows.Thirteen

end Wits.Gaussian.V14.Outer
