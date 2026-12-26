/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterDrift_M
public import WitsBenchmark.V14OuterLocal13Geometry

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow

namespace Local13

def argument (θ : ℝ) := (θ-3.29462462351828166)/0.004

theorem rate (θ : ℝ) : HasDerivAt argument ((250:ℕ)/((1:ℕ):ℝ)) θ := by
  refine HasDerivAt.congr_deriv (((hasDerivAt_id' θ).sub_const 3.29462462351828166).div_const 0.004) (Eq.symm ?_)
  norm_num

theorem cut_speed {θ : ℝ} (h : |θ-3.29462462351828166| ≤ 0.003) (i : Fin 14) :
    |deriv (fun y => location i (argument y)) θ| < 1.34 := by
  have hc : ∀ i, acceptable phaseB 250 1 0 134 (cuts i) = true := by decide +kernel
  have ht : |argument θ| ≤ phaseB.value := by
    rw [argument,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),
      div_le_iff₀ (by norm_num : (0:ℝ) < 0.004)]
    exact h.trans (by norm_num [phaseB,Axis.value])
  have hh := speed_limit (by decide) (by norm_num [phaseB,Axis.value]) ht (by decide) (hc i)
  have he := physical_speed (rate θ) hh
  norm_num at he ⊢
  exact he

theorem value_speed {θ : ℝ} (h : |θ-3.29462462351828166| ≤ 0.003) (i : Fin 13) :
    |deriv (fun y => value i (argument y)) θ - 1| < 0.39 := by
  have hc : ∀ i, acceptable phaseB 250 1 1 39 (constant i) = true := by decide +kernel
  have ht : |argument θ| ≤ phaseB.value := by
    rw [argument,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.004),
      div_le_iff₀ (by norm_num : (0:ℝ) < 0.004)]
    exact h.trans (by norm_num [phaseB,Axis.value])
  have hh := speed_limit (by decide) (by norm_num [phaseB,Axis.value]) ht (by decide) (hc i)
  have he := physical_speed (rate θ) hh
  norm_num at he ⊢
  exact he

end Local13

end Wits.Gaussian.V14.Outer
