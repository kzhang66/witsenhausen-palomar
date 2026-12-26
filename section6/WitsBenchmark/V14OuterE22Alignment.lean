/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterE22Weights
public import WitsBenchmark.V14OuterWide13Rates

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Align

def basis : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | k+2 => -basis k

def val (k : ℕ) : List ℤ → ℤ
  | [] => 0
  | c::C => basis k*c+val (k+1) C

theorem zero_basis (k : ℕ) : cheb k 0 = (basis k:ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [basis,cheb]
  | one => simp [basis,cheb]
  | more k ih _ => rw [basis,cheb,ih];simp

theorem zero_curve (k : ℕ) (C : List ℤ) : evaluate 0 ordinate k C = ordinate (val k C) := by
  induction C generalizing k with
  | nil => simp [val,ordinate,evaluate]
  | cons c C ih =>
    rw [val,evaluate,ih,zero_basis]
    unfold ordinate
    push_cast
    ring

theorem zero_profile (z : ℝ) (B : Polynomial) (k : ℕ) :
    evaluate z (evaluate 0 ordinate 0) k B = evaluate z ordinate k (B.map (val 0)) := by
  induction B generalizing k with
  | nil => rfl
  | cons b B ih => rw [List.map_cons,evaluate,evaluate,ih,zero_curve]

theorem match_cuts : ∀ i, val 0 (Wide13.cuts i) = val 0 (Local13.cuts i) := by decide +kernel
theorem match_cells : ∀ i, (Wide13.cells i).map (val 0) =
    (Local13.cells i).map (val 0) := by decide +kernel
theorem match_values : ∀ i, val 0 (Wide13.constant i) = val 0 (Local13.constant i) := by decide +kernel

theorem arguments : Wide13.argument phase = 0 ∧ Local13.argument phase = 0 := by
  simp [Wide13.argument,Local13.argument,phase]

theorem cuts (i : Fin 14) :
    Wide13.location i (Wide13.argument phase) = Local13.location i (Local13.argument phase) := by
  rw [arguments.1,arguments.2,Wide13.location,Local13.location,curve,curve,zero_curve,
    zero_curve,match_cuts]

theorem cells (i : Fin 13) (z : ℝ) : trial (Wide13.cells i) (Wide13.argument phase) z =
    trial (Local13.cells i) (Local13.argument phase) z := by
  rw [arguments.1,arguments.2,trial,trial,zero_profile,zero_profile,match_cells]

theorem values (i : Fin 13) :
    Wide13.value i (Wide13.argument phase) = Local13.value i (Local13.argument phase) := by
  rw [arguments.1,arguments.2,Wide13.value,Local13.value,curve,curve,zero_curve,
    zero_curve,match_values]

theorem sixth (alt : Bool) : |nominal alt phase-40.37166311| < 1e-8 := by
  have h₁ : val 0 (Local13.cuts 1) = -32297330490771480672000 := by decide +kernel
  have h₂ : val 0 (Local13.cuts 12) = 32297330490771661380800 := by decide +kernel
  unfold nominal
  rw [arguments.2]
  cases alt <;> norm_num [Local13.location,curve,zero_curve,h₁,h₂,ordinate,scale,abs_lt]
end Debit.Align

end Wits.Gaussian.V14.Outer
