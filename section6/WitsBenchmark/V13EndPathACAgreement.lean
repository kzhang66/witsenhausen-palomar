/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACReal_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

def phaseFit (d : Bool) (θ : ℝ) := if d then gridFit θ else fitted0 θ

theorem phase_real_row (ht : |θ-pinned| ≤ 0.004) (d q : Bool) (i : Fin 13) (x : ℝ) :
    cRow d q i θ x =
    (shortRow q (phaseFit d θ) (pointW (phaseCut θ) i x) (cellSeries θ i x):ℂ) := by
  have he (y : ℝ) : phaseReceiver d θ y = (phaseFit d θ y:ℂ) := by
    cases d
    · exact real_posterior θ y
    exact real_discrete_posterior ht y
  have hp (y : ℝ) : cPart d q i θ x y = (rowPart q (phaseFit d θ) (cellSeries θ i x) y:ℂ) := by
    rw [part_cast,cPart,profile_extension,he]
    rfl
  cases q <;> simp only [cRow,hp,intervalIntegral.integral_ofReal,profile_extension,
    diskNode_real,shortRow,Bool.false_eq_true,if_true,if_false] <;> push_cast <;> norm_num

theorem cRow_meshG (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (j : Fin 48) :
    cRow true true i θ (ruleNode j) = (meshG θ i j:ℂ) := by
  rw [phase_real_row ht,meshG,nodeSignal,nodePoint,phase_cell_value ht]
  rfl

theorem phase_endpoints (θ : ℝ) (i : Fin 13) :
    pointW (phaseCut θ) i 1 = phaseCut θ i.succ ∧
    pointW (phaseCut θ) i (-1) = phaseCut θ i.castSucc := by
  constructor
  · linarith only [(point_identity θ i 1).2]
  linarith only [(point_identity θ i (-1)).1]

theorem cJump_agree (ht : |θ-pinned| ≤ 0.004) (k : Fin 12) :
    cJump true k θ = (costJump true θ k:ℂ) := by
  rw [cJump,phase_real_row ht,phase_real_row ht,←phase_cell_value ht,←phase_cell_value ht,
    (phase_endpoints θ k.castSucc).1,(phase_endpoints θ k.succ).2,costJump,Complex.ofReal_sub]
  rfl

end Wits.Gaussian.V13.FixedPath
