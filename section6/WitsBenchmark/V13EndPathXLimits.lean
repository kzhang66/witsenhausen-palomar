/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXCuts_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

theorem row_goal (ht : |θ-pinned| ≤ 0.000000035)
    (h : totalBody true true θ+1/10^33 ≤ 1.767/10^30) (v : Fin 14 → ℝ) :
    fieldNorm (n:=12) (trialCells θ v) sourcePdf 0
      (Gfield (n:=12) (trialCells θ v) sourcePdf 0.04 0) ≤ rowLimit := by
  have hh := trial_square ht v
  have ha := (abs_lt.mp (residual_errors ht).1).2
  unfold rowLimit
  nlinarith only [hh,ha,h]

theorem seam_goal (ht : |θ-pinned| ≤ 0.000000035) (h₇ : v 7 = 0)
    (h : totalCostTerm true true θ+1/10^33 ≤ 2.66/10^32) :
    (∑ k : Fin 12, if (trialCells θ v k.succ).vl = 0 then (0:ℝ) else
      switchWeight (trialCells θ v) sourcePdf 0 k*jump (trialCells θ v) sourcePdf 0.04 0 k ^ 2)
    ≤ seamLimit^2 := by
  have ha := (abs_lt.mp (residual_errors ht).2.1).2
  apply (trial_seams ht h₇).trans
  unfold seamLimit
  linarith only [ha,h]

theorem two_residuals (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
    (h₇ : v 7 = 0)
    (h : totalBody true true θ+1/10^33 ≤ 1.767/10^30)
    (h' : totalCostTerm true true θ+1/10^33 ≤ 2.66/10^32) :
    (∀ x ∈ Icc (0:ℝ) 1, fieldNorm (n:=12) (trialCells θ v) sourcePdf x
      (Gfield (n:=12) (trialCells θ v) sourcePdf 0.04 0) ≤ 2.5*rowLimit) ∧
    ((∑ k : Fin 12, if (trialCells θ v k.succ).vl = 0 then (0:ℝ) else
      switchWeight (trialCells θ v) sourcePdf 0 k*jump (trialCells θ v) sourcePdf 0.04 0 k ^ 2)
    ≤ seamLimit^2) :=
  ⟨trial_ordinary ht hv (row_goal ht h v),seam_goal ht h₇ h'⟩

end Wits.Gaussian.V13.FixedPath
