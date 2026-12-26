/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACMajor_M
public import WitsBenchmark.V13EndPathACScale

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

theorem g_disk (i : Fin 13) (j : Fin 48) : PhaseDisk (fun t => meshG t i j) := by
  exact disk_rescale (G:=fun z => cRow true true i z (ruleNode j))
    (fun _ hz => cRow_diff (phase_regular hz true) _ _ _)
    (fun _ hz => (cRow_bound hz (nodes_checked j).2.le _ _ _).le.trans (by norm_num))
    fun θ ht => by simp only [cRow_meshG ht,Complex.ofReal_re]

theorem jump_disk (k : Fin 12) : PhaseDisk (fun t => costJump true t k) := by
  exact disk_rescale (G:=cJump true k)
    (fun _ hz => cJump_diff (phase_regular hz true) k)
    (fun _ hz => (cJump_bound hz _ _).le.trans (by norm_num))
    fun θ ht => by rw [cJump_agree ht,Complex.ofReal_re]

theorem residuals_of_test (ht : |θ-pinned| ≤ 0.000000035) (hs : residualTest) :
    phaseResiduals θ :=
  residuals_from_samples ht g_disk jump_disk hs.1 hs.2

end Wits.Gaussian.V13.FixedPath
