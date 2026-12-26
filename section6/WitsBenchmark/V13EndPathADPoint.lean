/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADSecond

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def partF (q : Bool) (e z : ℝ) := if q then e*(1+e*z/2) else e^2
def partD (q : Bool) (e z c d : ℝ) :=
  if q then c*(1+e*z)-e^2*d/2 else 2*e*c
def obsVal (q : Bool) (y u b : ℝ) := partF q (u-b) (y-u)*gauss (y-u)
def obsDot (q : Bool) (y u b d w : ℝ) :=
  (partD q (u-b) (y-u) (d-w) d+partF q (u-b) (y-u)*((y-u)*d))*gauss (y-u)
def activeObs (q : Bool) (θ : ℝ) (i : Fin 13) (x y : ℝ) :=
  obsVal q y (cellSeries θ i x) (fitted0 θ y)
def activeDot (q : Bool) (θ : ℝ) (i : Fin 13) (x y : ℝ) :=
  obsDot q y (cellSeries θ i x) (fitted0 θ y) (argD θ i x) (fitPrime θ y)

theorem active_is_row (q : Bool) (θ : ℝ) (i : Fin 13) (x y : ℝ) :
    activeObs q θ i x y = rowPart q (fitted0 θ) (cellSeries θ i x) y := by cases q <;> rfl

theorem obs_derivative {g h : ℝ → ℝ} {d w : ℝ}
    (hg : HasDerivAt g d θ) (hh : HasDerivAt h w θ) (q : Bool) (y : ℝ) :
    HasDerivAt (fun t => obsVal q y (g t) (h t)) (obsDot q y (g θ) (h θ) d w) θ := by
  have he := hg.sub hh
  have hz := hg.const_sub y
  have ha := (gauss_deriv _).comp θ hz
  cases q
  · refine HasDerivAt.congr_deriv (f:=fun t => obsVal false y (g t) (h t)) ((he.pow 2).mul ha) ?_
    change _ = obsDot false y (g θ) (h θ) d w
    simp [obsDot,partD,partF]
    try ring
  refine HasDerivAt.congr_deriv (f:=fun t => obsVal true y (g t) (h t)) ((he.mul (((he.mul hz).div_const 2).const_add 1)).mul ha) ?_
  simp [obsDot,partD,partF]
  try ring

theorem active_diff (ht : |θ-pinned| ≤ 0.004) (q : Bool) (i : Fin 13) (x y : ℝ) :
    HasDerivAt (fun t => activeObs q t i x y) (activeDot q θ i x y) θ :=
  obs_derivative (argU_diff θ i x) (fit_phase_deriv ht y) q y

end Wits.Gaussian.V13.FixedPath
