/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferZEnvSixth_M
public import Wits.RemoteTheorem

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
open Reference (classical)
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Remote
namespace Exterior
variable {T h : ℝ → ℝ}

def center := Icc (-49.4:ℝ) 49.4
def centerLaw := ProbabilityTheory.cond classical.source center
def centerWeight (T : ℝ → ℝ) (y : ℝ) :=
  classical.source.real center * Gaussian.density (centerLaw.map T) y
def centerMean (T : ℝ → ℝ) := post (centerLaw.map T)
theorem center_pos : classical.source center ≠ 0 := by
  intro h
  have he := gaussianReal_absolutelyContinuous' 0 classical.Vpos h
  norm_num [center,Real.volume_Icc] at he
def flipDensity (p : ℝ → ℝ) (y : ℝ) := p (-y)
end Exterior
end Wits.Gaussian.V14.InlineTransfer
