/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMassRise
public import WitsBenchmark.PracSlopes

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

open Route
variable {s i : ℕ}

def clipped (Y : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if i=0 then Y (i+1) else
    min (Y (i+1)) (clipped Y i*(i+1)^2/i^2)

theorem clip_under (Y : ℕ → ℕ) (i : ℕ) : clipped Y i ≤ Y i := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    rw [clipped]
    split
    · exact le_rfl
    exact min_le_left _ _

theorem clip_falling (Y : ℕ → ℕ) (i : ℕ) : clipped Y (i+1)*i^2 ≤ clipped Y i*(i+1)^2 := by
  by_cases h : i = 0
  · simp [h,clipped]
  conv => lhs;lhs;rw [clipped,if_neg h]
  exact (Nat.le_div_iff_mul_le (pow_pos (Nat.pos_of_ne_zero h) _)).mp (min_le_right _ _)

theorem clip_rising {Y : ℕ → ℕ} (hm : Monotone Y) (i : ℕ) :
    clipped Y i ≤ clipped Y (i+1) := by
  have hh := (clip_under Y i).trans (hm (Nat.le_succ i))
  conv => rhs;rw [clipped]
  split
  · exact hh
  next h =>
    refine le_min hh ((Nat.le_div_iff_mul_le (pow_pos (Nat.pos_of_ne_zero h) _)).mpr ?_)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem clipped_good {Y : ℕ → ℕ} (hm : Monotone Y) :
    Grid (fun i => (clipped Y i:ℝ)) := by
  refine ⟨fun _ => Nat.cast_nonneg _,fun i _ => Nat.cast_le.mpr (clip_rising hm i),?_⟩
  intro i _
  unfold axis
  exact_mod_cast clip_falling Y i

def prepared (s i : ℕ) := clipped (intGrid s) i

theorem guaranteed (hs : 88 ≤ s) (hS : s ≤ 200) (i : ℕ) : prepared s i ≤ gridInt s i := by
  rw [← exact_grid hs hS];exact clip_under _ _

end Wits.Gaussian.Local.Table
