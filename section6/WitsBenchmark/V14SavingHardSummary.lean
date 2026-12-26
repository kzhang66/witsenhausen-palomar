/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHardBlock15
public import WitsBenchmark.V14SavingCone_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard
theorem increasing {f : ℕ → ℕ} {n : ℕ} (h : Checked f n) :
    StrictMonoOn (fun i => key (f i)) (Iio n) := by
  intro i _ j hj hij
  change j < n at hj
  induction j with
  | zero => omega
  | succ j ih =>
    have hu := (h (j+1) hj).2.resolve_left (by omega)
    rw [Nat.add_sub_cancel] at hu
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl|hh
    · exact hu
    exact (ih hh (by omega)).trans hu



theorem residual_inputs (i : ℕ) (hi : i < 11963) :
    let u := row i
    Good u ∧ (1.5:ℝ) ≤ (D u:ℝ)/40 ∧
    (R u:ℝ)/2000 = 4+(I u:ℝ)/10+(J u:ℝ)/40 ∧
    (G u:ℝ)/20000 = ((J u:ℝ)+D u)/40-min 0.175 (0.042*((J u:ℝ)+1)/40) := by
  let u := row i
  have hh : Good u := (checked11963 i hi).1
  refine ⟨hh,?_⟩
  obtain ⟨_,_,h₁,h₂,h₃,h₄,_,_,h₅,h₆,_⟩ := hh
  have hd : (102:ℝ) ≤ D u := by exact_mod_cast h₃
  have hr : (R u:ℝ) = 8000 + 200*(I u:ℝ)+50*(J u:ℝ) := by exact_mod_cast h₅
  have hg : (G u:ℝ) = 500*((J u:ℝ)+D u)-min 3500 (21*((J u:ℝ)+1)) := by
    rw [h₆,Nat.cast_sub (by omega)]
    push_cast; rfl
  change (1.5:ℝ) ≤ (D u:ℝ)/40 ∧ (R u:ℝ)/2000 = 4+(I u:ℝ)/10+(J u:ℝ)/40 ∧
    (G u:ℝ)/20000 = ((J u:ℝ)+D u)/40-min 0.175 (0.042*((J u:ℝ)+1)/40)
  refine ⟨by linarith only [hd],by linarith only [hr],?_⟩
  rw [hg]
  have hj : (J u:ℝ) ≤ 142 := by exact_mod_cast h₂
  rw [min_eq_right (by linarith only [hj] : 21*((J u:ℝ)+1) ≤ 3500),
    min_eq_right (by linarith only [hj] : 0.042*((J u:ℝ)+1)/40 ≤ 0.175)]
  ring

theorem unique_cases :
    ((Finset.range 11963).image (fun i => key (row i))).card = 11963 := by
  rw [Finset.card_image_of_injOn,Finset.card_range]
  simpa only [Finset.coe_range] using (increasing checked11963).injOn

end Hard
end Wits.Gaussian.V14.Saving
