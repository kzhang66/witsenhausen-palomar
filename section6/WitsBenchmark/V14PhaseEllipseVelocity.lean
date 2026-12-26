/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseColumns
public import WitsBenchmark.V13EndPathYFrobenius

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 160000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

def along (v : Fin 14 → ℝ) (t : ℝ) := fun k => t*v k

theorem scaled_lift (v : Fin 14 → ℝ) (t : ℝ) (i : Fin 13) :
    lifted (along v t) i = t*lifted v i := by
  simp only [lifted,along,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem trial_value (θ : ℝ) (v : Fin 14 → ℝ) (t : ℝ) (i : Fin 13) (x : ℝ) :
    val (trialCells θ v i) t x = raised θ (along v t) i x := by
  rw [raised,scaled_lift]
  rfl

theorem trial_density (θ : ℝ) (v : Fin 14 → ℝ) (t y : ℝ) :
    total (trialCells θ v) sourcePdf y 0 t = density θ (along v t) y := by
  refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr ?_
  intro x _
  simp only [V13.Flow.density,zed,trial_value,mul_zero,add_zero]
  exact mul_comm _ _

theorem trial_receiver (θ : ℝ) (v : Fin 14 → ℝ) (t y : ℝ) :
    postAt (trialCells θ v) sourcePdf t y = fitted θ (along v t) y := by
  rw [postAt,receiver,trial_density,fitted]
  congr 1
  refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr ?_
  intro x _
  simp only [inside,V13.Flow.density,zed,trial_value,mul_zero,add_zero,sub_zero,id_eq]
  ring

end Ellipse

end Wits.Gaussian.V14.Phase
