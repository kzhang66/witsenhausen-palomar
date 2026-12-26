/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZMassError
public import WitsBenchmark.V13EndPathZAmplitude
public import WitsBenchmark.V13EndPathZJet

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}


def nodePoint (θ : ℝ) (i : Fin 13) (j : Fin 48) := pointW (phaseCut θ) i (ruleNode j)
def nodeSignal (θ : ℝ) (i : Fin 13) (j : Fin 48) := realSignal θ i (nodePoint θ i j)
def nodeWeight (θ : ℝ) (i : Fin 13) (j : Fin 48) :=
  ruleCoeff j*(phaseLength θ i/2)*sourcePdf (nodePoint θ i j)
def singleDensity (θ y : ℝ) (i : Fin 13) (j : Fin 48) :=
  nodeWeight θ i j * gauss (y-nodeSignal θ i j)
def gridDensity (θ y : ℝ) := ∑ i, ∑ j, singleDensity θ y i j
def gridFit (θ y : ℝ) :=
  (∑ i, ∑ j, singleDensity θ y i j*nodeSignal θ i j)/gridDensity θ y

def phaseCell (θ : ℝ) (i : Fin 13) := Icc (phaseCut θ i.castSucc) (phaseCut θ i.succ)

theorem width_pos (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    0 < phaseLength θ i := (by norm_num : (0:ℝ)<6.58).trans (lengths ht i).1

theorem point_identity (θ : ℝ) (i : Fin 13) (z : ℝ) :
    pointW (phaseCut θ) i z-phaseCut θ i.castSucc = phaseLength θ i/2*(z+1) ∧
    phaseCut θ i.succ-pointW (phaseCut θ) i z = phaseLength θ i/2*(1-z) := by
  unfold pointW phaseLength spanW
  constructor <;> ring

theorem phase_point (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13)
    {z : ℝ} (hz : |z| ≤ 1) : pointW (phaseCut θ) i z ∈ phaseCell θ i := by
  have hp := width_pos ht i
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  unfold phaseCell
  rw [mem_Icc,←sub_nonneg,←sub_nonneg (a:=phaseCut θ i.succ),
    (point_identity θ i z).1,(point_identity θ i z).2]
  exact ⟨mul_nonneg (by positivity) (by linarith),mul_nonneg (by positivity) (by linarith)⟩

theorem from_cell (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (z : ℝ) :
    realSignal θ i (pointW (phaseCut θ) i z) = cellSeries θ i z := by
  have hp := width_pos ht i
  rw [realSignal,localZ,(point_identity θ i z).1]
  congr 1
  field_simp; ring

theorem grid_weight (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    0.00658 < ruleCoeff j*(phaseLength θ i/2) := by
  have hn := (nodes_checked j).1
  have hw := (lengths ht i).1
  nlinarith only [hn,hw]

theorem single_pos (ht : |θ-pinned| ≤ 0.000000035) (y : ℝ) (i : Fin 13) (j : Fin 48) :
    0 < singleDensity θ y i j :=
  mul_pos (mul_pos (lt_trans (by norm_num) (grid_weight ht i j)) (sourcePdf_pos _))
    (mul_pos norm_pos (Real.exp_pos _))

end Wits.Gaussian.V13.FixedPath
