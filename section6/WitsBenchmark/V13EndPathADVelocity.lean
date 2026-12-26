/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADFitRate

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def dotV (θ : ℝ) (i : Fin 13) (x : ℝ) := (nodeOp i (phaseS θ) x).re
def dotD (θ : ℝ) (i : Fin 13) (x : ℝ) := (accelerationDisk i θ x).re
def dotZ (θ : ℝ) (i : Fin 13) (x : ℝ) := (mixedDisk i θ x).re
def dotB (θ : ℝ) (j : Fin 14) := (phaseOp (indexCut j) (phaseS θ)).re
def dotE (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  dotD θ i x - (((dotV θ i x*argZ θ i x + argV θ i x*dotZ θ i x)*2*phaseLength θ i-
    argV θ i x*argZ θ i x*2*argL θ i)/(phaseLength θ i)^2)

theorem rateB_diff (θ : ℝ) (j : Fin 14) : HasDerivAt (fun t => argB t j) (dotB θ j) θ :=
  (phaseOp_diff (g:=phaseD) (indexCut j) (ph_second θ)).real_of_complex

theorem rateV_diff (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => argV t i x) (dotV θ i x) θ :=
  (disk_derivatives i θ x).2.2.2.real_of_complex

theorem rateD_diff (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => argD t i x) (dotD θ i x) θ :=
  (signal_calculus i θ x).2.1.real_of_complex

theorem rateZ_diff (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => argZ t i x) (dotZ θ i x) θ :=
  (signal_calculus i θ x).2.2.2.2.real_of_complex

theorem rateE_diff (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => argE t i x) (dotE θ i x) θ := by
  simp_rw [ell_formula]
  exact (rateD_diff θ i x).sub ((((rateV_diff θ i x).mul (rateZ_diff θ i x)).mul_const _).div
    (argL_diff θ i) (wide_len ht i).ne')

end Wits.Gaussian.V13.FixedPath
