/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACBlend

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

def phaseDen (d : Bool) (τ : ℂ) (y : ℝ) := ∑ i, phaseBlend d (phaseKernel i τ y)
def phaseNum (d : Bool) (τ : ℂ) (y : ℝ) :=
  ∑ i, phaseBlend d (fun x => phaseKernel i τ y x * signalDisk i τ x)
def phaseReceiver (d : Bool) (τ : ℂ) (y : ℝ) := phaseNum d τ y/phaseDen d τ y

theorem phase_signal_cont (i : Fin 13) (τ : ℂ) : Continuous (fun x : ℝ => signalDisk i τ x) :=
  (show Continuous (signalDisk i τ) from continuous_iff_continuousAt.mpr
    fun x => (signal_calculus i τ x).2.2.1.continuousAt).comp Complex.continuous_ofReal

theorem phase_kernel_cont (i : Fin 13) (τ : ℂ) (y : ℝ) : Continuous (phaseKernel i τ y) := by
  have hs := phase_signal_cont i τ
  unfold phaseKernel phaseSource complexPhi diskNode nodeOp
  fun_prop

theorem phase_moment_bounds (ht : phaseOk τ) (hy : |y| ≤ 60) (d : Bool) :
    phasePair (phaseDen d τ y) (phaseNum d τ y) := by
  apply phasePair.sum
  intro i
  exact phasePair.blend (phase_kernel_cont i τ y)
    ((phase_kernel_cont i τ y).mul (phase_signal_cont i τ))
    (fun x hx => phase_weight_pair ht hx hy i) d

theorem phase_mean_bound (ht : phaseOk τ) (hy : |y| ≤ 60) (d : Bool) :
    phaseDen d τ y ≠ 0 ∧
    0.8205*(∑ i, phaseMass d (fun x => ‖phaseKernel i τ y x‖)) ≤ ‖phaseDen d τ y‖ ∧
    ‖phaseReceiver d τ y‖ < 57 := by
  have h := phase_moment_bounds ht hy d
  refine ⟨h.ne,le_trans ?_ (Complex.re_le_norm _),h.ratio⟩
  rw [phaseDen,Complex.re_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => phase_mass_lower (phase_kernel_cont i τ y)
    (fun x hx => phaseKernel_cone ht hx hy i) d

end Wits.Gaussian.V13.FixedPath
