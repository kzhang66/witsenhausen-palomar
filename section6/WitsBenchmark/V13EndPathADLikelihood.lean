/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADContinuity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}
variable {A : Type} [TopologicalSpace A] {T X Y : A → ℝ}

theorem argP_cont (ht : Continuous T) (hy : Continuous Y) (hx : Continuous X) (i : Fin 13) :
    Continuous (fun p => rowMass (T p) (Y p) i (X p)) :=
  (argW_cont ht hx i).mul
    ((continuous_iff_continuousAt.mpr fun z => (gauss_deriv z).continuousAt).comp
      (hy.sub (argU_cont ht hx i)))

theorem rateP_cont (ht : Continuous T) (hy : Continuous Y) (hx : Continuous X) (i : Fin 13) :
    Continuous (fun p => rateP (T p) (Y p) i (X p)) := by
  have hu := argU_cont ht hx i
  have hv := argD_cont ht hx i
  have hp := argP_cont ht hy hx i
  have hw := rateW_cont ht hx i
  unfold rateP gauss
  fun_prop

def rateN (θ y : ℝ) (i : Fin 13) (x : ℝ) :=
  rateP θ y i x*cellSeries θ i x + rowMass θ y i x*argD θ i x
def denPrime (θ y : ℝ) := ∑ i, referenceW (rateP θ y i)
def momPrime (θ y : ℝ) := ∑ i, referenceW (rateN θ y i)
def fitPrime (θ y : ℝ) := (momPrime θ y-denPrime θ y*fitted0 θ y)/density0 θ y

theorem rateN_cont (ht : Continuous T) (hy : Continuous Y) (hx : Continuous X) (i : Fin 13) :
    Continuous (fun p => rateN (T p) (Y p) i (X p)) :=
  ((rateP_cont ht hy hx i).mul (argU_cont ht hx i)).add
    ((argP_cont ht hy hx i).mul (argD_cont ht hx i))

theorem den_phase_deriv (θ y : ℝ) : HasDerivAt (fun s => density0 s y) (denPrime θ y) θ := by
  exact HasDerivAt.sum (u:=Finset.univ) (A:=fun i t => referenceW (rowMass t y i))
    fun i _ => fixed_interval (F:=fun t => rowMass t y i) (G:=fun t => rateP t y i)
      (argP_cont continuous_fst continuous_const continuous_snd i)
      (rateP_cont continuous_fst continuous_const continuous_snd i)
      (fun t x => argP_diff t y i x) θ (-1) 1

theorem mom_phase_deriv (θ y : ℝ) : HasDerivAt (fun s => moment0 s y) (momPrime θ y) θ := by
  exact HasDerivAt.sum (u:=Finset.univ) (A:=fun i t =>
    referenceW (fun x => rowMass t y i x*cellSeries t i x))
    fun i _ => fixed_interval (F:=fun t x => rowMass t y i x*cellSeries t i x)
      (G:=fun t => rateN t y i)
      ((argP_cont continuous_fst continuous_const continuous_snd i).mul
        (argU_cont continuous_fst continuous_snd i))
      (rateN_cont continuous_fst continuous_const continuous_snd i)
      (fun t x => (argP_diff t y i x).mul (argU_diff t i x)) θ (-1) 1

end Wits.Gaussian.V13.FixedPath
