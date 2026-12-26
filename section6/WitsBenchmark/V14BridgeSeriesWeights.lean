/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeBranchLift

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open ClassicalBounds ClassicalBounds.Strips Central
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
variable {θ x y u v : ℝ}
def gate (k : ℕ) : ℕ := if k=0 then 25 else 28
def derivativeGate (k : ℕ) : ℕ := if k=1 then 25 else 28
def shiftWeight (i : Fin 13) := ∑ k : Fin 11,
  moment2 (coeffRow i k) * 250 * gate k.val
def positionWeight (i : Fin 13) := ∑ k : Fin 11,
  (central (coeffRow i k)).natAbs * k.val^2 * derivativeGate k.val
def outside (i : Fin 13) := i.val=0 ∨ i.val=12
instance (i : Fin 13) : Decidable (outside i) := by unfold outside;infer_instance
def phaseLimit (i : Fin 13) : ℕ := if outside i then 1376 else 1273
def minWidth (i : Fin 13) : ℕ := if outside i then 902 else 658
set_option maxHeartbeats 90000000
set_option maxRecDepth 24000
theorem integer_weights : ∀ i : Fin 13, shiftWeight i*1000 ≤ phaseLimit i*25*arcScale ∧
    positionWeight i*1000 ≤ 147*25*arcScale ∧
    (minWidth i:ℤ)*arcScale ≤ (cutZ i.succ-cutZ i.castSucc)*100 := by decide +kernel
theorem full_velocities : ∀ i : Fin 14, moment2 (arcColumns (initial i)) * 250 * 1000 ≤
    1322 * arcScale := by decide +kernel


end Wits.Gaussian.V14.Inward.Arc
