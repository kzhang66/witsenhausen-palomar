/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYAllowance_M
public import WitsBenchmark.V13EndPathYNodeCap_T_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def responseEnergy (θ : ℝ) (v : Fin 14 → ℝ) (x a : ℝ) :=
  pairing (n:=12) (trialCells θ v) sourcePdf x
    (gfield (n:=12) (trialCells θ v) sourcePdf 0.04 a)
    (gfield (n:=12) (trialCells θ v) sourcePdf 0.04 a)

def crossEnergy (θ : ℝ) (v : Fin 14 → ℝ) (x a : ℝ) :=
  gram (n:=12) (trialCells θ v) sourcePdf 0.04 x a

structure NodeInclusion (θ : ℝ) (v : Fin 14 → ℝ) (x a : ℝ) where
  wt : Fin 13 → Fin 48 → ℝ
  g : Fin 13 → Fin 48 → Fin 11 → ℝ
  γ : Fin 13 → Fin 48 → Fin 11 → ℝ
  trueGram : RM
  trueCross : RM
  sampled : RM
  weights_lo : ∀ i j, 0 ≤ wt i j
  weights_hi : ∀ i j, wt i j ≤ barMass i j
  node_upper : ∀ i j k, |g i j k| ≤ γ i j k
  sum_upper : ∀ i j, nodeForm barMass γ i j ≤ valueMat (get11 outerN) i j
  cross_interval : crossAdmits sampled
  energy : responseEnergy θ v x a = quad11 trueGram (scaledVel v)
  cross : crossEnergy θ v x a = quad11 trueCross (scaledVel v)
  errorGram : ∀ i j, |trueGram i j-nodeForm wt g i j| ≤ matrixPad
  errorCross : ∀ i j, |trueCross i j-sampled i j| ≤ matrixPad

variable {x a : ℝ}

theorem response_upper (h : NodeInclusion θ v x a) :
    responseEnergy θ v x a ≤ 0.000430*speedZero v^2 := by
  rw [h.energy,←speed_square]
  refine room_above h.errorGram (scaledVel v) ?_
  rw [←gram_node]
  refine (gram_absolute h.weights_lo h.weights_hi h.node_upper _).trans ?_
  exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (h.sum_upper k l) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem cross_lower (h : NodeInclusion θ v x a) :
    0.0535*speedZero v^2 ≤ crossEnergy θ v x a := by
  rw [h.cross,←speed_square]
  exact room_below h.errorCross h.cross_interval _

end Wits.Gaussian.V13.FixedPath
