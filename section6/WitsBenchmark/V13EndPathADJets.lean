/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def argX (θ : ℝ) (i : Fin 13) := pointW (phaseCut θ) i
def argV (θ : ℝ) (i : Fin 13) (x : ℝ) := (nodeRate i θ x).re
def argD (θ : ℝ) (i : Fin 13) (x : ℝ) := (velocityDisk i θ x).re
def argZ (θ : ℝ) (i : Fin 13) (x : ℝ) := (slopeDisk i θ x).re
def argL (θ : ℝ) (i : Fin 13) := (lengthRate i θ).re
def argB (θ : ℝ) (j : Fin 14) := (phaseOp (indexCut j) (phaseD θ)).re
def argE (θ : ℝ) (i : Fin 13) (x : ℝ) := (ell i θ x).re
def argW (θ : ℝ) (i : Fin 13) := sourceW (phaseCut θ) i

theorem argU_diff (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => cellSeries t i x) (argD θ i x) θ := by
  simpa only [profile_extension,Complex.ofReal_re,argD] using
    (signal_calculus i θ x).1.real_of_complex

theorem argZ_diff (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (cellSeries θ i) (argZ θ i x) x := by
  simpa only [profile_extension,Complex.ofReal_re,argZ] using
    (signal_calculus i θ x).2.2.1.real_of_complex

theorem argX_diff (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => argX t i x) (argV θ i x) θ := by
  simpa only [diskNode_real,Complex.ofReal_re,argX,argV] using
    (disk_derivatives i θ x).2.2.1.real_of_complex

theorem argL_diff (θ : ℝ) (i : Fin 13) :
    HasDerivAt (fun t => phaseLength t i) (argL θ i) θ := by
  simpa only [diskLength,length_extension,Complex.ofReal_re,argL] using
    (disk_derivatives i θ 0).1.real_of_complex

theorem argB_diff (θ : ℝ) (j : Fin 14) :
    HasDerivAt (fun t => phaseCut t j) (argB θ j) θ := by
  simpa only [phaseCut,indexCut,original_extension,Complex.ofReal_re,argB] using
    (phaseOp_diff (g:=phaseT) (indexCut j) (ph_first θ)).real_of_complex

end Wits.Gaussian.V13.FixedPath
