/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTwoGaps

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

open Sites
variable {s i : ℕ} {p q : ℕ}

def lowerGap (g : ℝ) := ⌊g/0.04⌋.toNat

theorem gap_number (hl : 4.6 ≤ g) (hu : g < 8) :
    88 ≤ lowerGap g ∧ lowerGap g + 1 ≤ 200 ∧ knot0 g = gap (lowerGap g) := by
  have h1 : (115:ℤ) ≤ ⌊g/0.04⌋ := Int.le_floor.mpr (by rw [le_div_iff₀ (by norm_num)];push_cast;linarith)
  have h2 : ⌊g/0.04⌋ < (200:ℤ) := Int.floor_lt.mpr (by rw [div_lt_iff₀ (by norm_num)];push_cast;linarith)
  unfold lowerGap
  refine ⟨by omega,by omega,?_⟩
  have h3 : ((⌊g/0.04⌋.toNat:ℕ):ℤ) = ⌊g/0.04⌋ := Int.toNat_of_nonneg (by omega)
  rw [gap,knot0,← Int.cast_natCast, h3];ring

theorem rounded_step (z t : ℝ) (hg : knot0 g=gap s) :
    move (z+g) t-move z t = gap s ∨ move (z+g) t-move z t = gap (s+1) := by
  have hh := (gap_round z (z+g)).2 t
  rw [add_sub_cancel_left,mul_add,mul_one] at hh
  rwa [step_up,← hg]

theorem knots_discrete (hi : move (z+g) t-move z t = gap i) (hg : knot0 g=gap s) :
    i=s ∨ i=s+1 := by
  have he : ∀ k l : ℕ, gap k = gap l → k=l := by
    intro k l hkl
    unfold gap at hkl
    exact Nat.cast_injective (R:=ℝ) (by linarith)
  have hh := rounded_step z t hg
  rw [hi] at hh
  exact hh.imp (he _ _) (he _ _)

def envelope (m n g z t : ℝ) :=
  capPrice (lowerGap g) m n (move (z+g) t-move z t)

theorem round_cap (hl : 4.6 ≤ g) (hu : g < 8) (hi : move (z+g) t-move z t = gap i)
    (hp : (p:ℝ)/10^11 ≤ m) (hq : (q:ℝ)/10^11 ≤ n) :
    due i p q ≤ envelope m n g z t := by
  rw [envelope,hi]
  exact cap_over (knots_discrete hi (gap_number hl hu).2.2) hp hq

end Wits.Gaussian.Local.Table
