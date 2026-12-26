/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterDrift_M
public import WitsBenchmark.V14OuterArcGeometry

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow

namespace Arc

def argument (θ : ℝ) := 2*θ/3.29462462351828166-1

theorem rate (θ : ℝ) : HasDerivAt argument ((200000000000000000:ℕ)/((329462462351828166:ℕ):ℝ)) θ := by
  refine HasDerivAt.congr_deriv ((((hasDerivAt_id' θ).const_mul 2).div_const 3.29462462351828166).sub_const 1) (Eq.symm ?_)
  norm_num

theorem cut_speed {θ : ℝ} (h : 0 ≤ θ ∧ θ ≤ 3.356) (i : Fin 13) :
    |deriv (fun y => location i (argument y)) θ| < 1.34 := by
  have hc : ∀ i, acceptable phaseA 200000000000000000 329462462351828166 0 134 (cuts i) = true := by decide +kernel
  have ht : |argument θ| ≤ phaseA.value := phase_ellipse h.1 h.2
  have hh := speed_limit (by decide) (by norm_num [phaseA,Axis.value]) ht (by decide) (hc i)
  have he := physical_speed (rate θ) hh
  norm_num at he ⊢
  exact he

theorem value_speed {θ : ℝ} (h : 0 ≤ θ ∧ θ ≤ 3.356) (i : Fin 12) :
    |deriv (fun y => value i (argument y)) θ - 1| < 0.39 := by
  have hc : ∀ i, acceptable phaseA 200000000000000000 329462462351828166 1 39 (constant i) = true := by decide +kernel
  have ht : |argument θ| ≤ phaseA.value := phase_ellipse h.1 h.2
  have hh := speed_limit (by decide) (by norm_num [phaseA,Axis.value]) ht (by decide) (hc i)
  have he := physical_speed (rate θ) hh
  norm_num at he ⊢
  exact he

end Arc

end Wits.Gaussian.V14.Outer
