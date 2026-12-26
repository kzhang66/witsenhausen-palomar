/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACAgreement
public import WitsBenchmark.V13EndPathACModulus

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

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

def argumentDisk (z : ℂ) := (pinned:ℂ)+0.004/3.5*z

theorem argumentDisk_bound (hz : ‖Z‖ ≤ 3.5) : phaseOk (argumentDisk Z) := by
  rw [phaseOk,argumentDisk,add_sub_cancel_left,norm_mul,
    show ‖(0.004:ℂ)/3.5‖ = (0.004:ℝ)/3.5 by rw [norm_div];norm_num]
  linarith only [hz]

theorem disk_rescale {g : ℝ → ℝ} {G : ℂ → ℂ}
    (hd : ∀ z, phaseOk z → DifferentiableAt ℂ G z)
    (hb : ∀ z, phaseOk z → ‖G z‖ ≤ 10^8)
    (he : ∀ θ : ℝ, |θ-pinned| ≤ 0.004 → (G θ).re = g θ) : PhaseDisk g := by
  refine ⟨G ∘ argumentDisk,?_,fun z hz => hb _ (argumentDisk_bound hz),?_⟩
  · intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact ((hd _ (argumentDisk_bound hz)).comp z (by unfold argumentDisk;fun_prop)).differentiableWithinAt
  intro x hx
  have hz : |pinned+0.004/3.5*x-pinned| ≤ 0.004 := by
    rw [add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.004/3.5)]
    linarith only [hx]
  rw [Function.comp_apply,argumentDisk,centerRow,
    show (pinned:ℂ)+0.004/3.5*(x:ℂ) = ((pinned+0.004/3.5*x:ℝ):ℂ) by push_cast;norm_num]
  exact he _ hz

end Wits.Gaussian.V13.FixedPath
