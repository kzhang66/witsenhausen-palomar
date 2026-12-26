/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABScale

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

variable {τ : ℂ}

theorem disk_displacement {K : ℝ} (hd : Differentiable ℂ F)
    (hb : ∀ z : ℂ, ‖z-(pinned:ℂ)‖ ≤ 0.004 → ‖deriv F z‖ ≤ K)
    (ht : ‖τ-(pinned:ℂ)‖ ≤ 0.004) : ‖F τ-F pinned‖ ≤ K*‖τ-(pinned:ℂ)‖ :=
  Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hd z)
    (fun z hz => hb z (by rwa [Metric.mem_closedBall,dist_eq_norm] at hz))
    (convex_closedBall (pinned:ℂ) 0.004) (Metric.mem_closedBall_self (by norm_num))
    (by rwa [Metric.mem_closedBall,dist_eq_norm])

theorem phase_changes (ht : ‖τ-(pinned:ℂ)‖ ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖diskNode i τ x-diskNode i pinned x‖ ≤ 1.34*‖τ-(pinned:ℂ)‖ ∧
    ‖diskLength i τ-diskLength i pinned‖ ≤ 1.34*‖τ-(pinned:ℂ)‖ ∧
    ‖signalDisk i τ x-signalDisk i pinned x‖ ≤ 1.39*‖τ-(pinned:ℂ)‖ := by
  exact ⟨disk_displacement (F:=fun s => diskNode i s x)
    (fun s => (disk_derivatives i s x).2.2.1.differentiableAt)
    (fun _ hs => (phase_disk_geometry hs hx i).1.le) ht,
    disk_displacement (F:=diskLength i) (fun s => (disk_derivatives i s x).1.differentiableAt)
    (fun _ hs => (phase_disk_geometry hs hx i).2.1.le) ht,
    disk_displacement (F:=fun s => signalDisk i s x)
    (fun s => (signal_calculus i s x).1.differentiableAt)
    (fun _ hs => (phase_disk_geometry hs hx i).2.2.1.le) ht⟩

theorem phase_switch_motion (ht : |θ-pinned| ≤ 0.000000035) (j : Fin 14) :
    |phaseCut θ j-phaseCut pinned j| ≤ 1.34*0.000000035 := by
  let F := fun s : ℂ => phaseOp (indexCut j) (phaseT s)
  have hd (s : ℂ) : HasDerivAt F (phaseOp (indexCut j) (phaseD s)) s :=
    phaseOp_diff _ (ph_first s)
  have hh := disk_displacement (F:=F) (K:=1.34) (fun s => (hd s).differentiableAt)
    (fun s hs => by rw [(hd s).deriv];exact (switch_control hs j).1.le)
    (disk_real (show |θ-pinned| ≤ 0.004 from ht.trans (by norm_num)))
  unfold F at hh
  rw [indexCut,original_extension,original_extension,←Complex.ofReal_sub,←Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ht (by norm_num))

end Wits.Gaussian.V13.FixedPath
