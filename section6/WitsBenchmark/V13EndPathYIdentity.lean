/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXLink

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


def phaseCost (θ : ℝ) := actualL θ 0 0

theorem phase_zero (θ : ℝ) (v : Fin 14 → ℝ) : actualL θ v 0 = phaseCost θ := by
  have he (v : Fin 14 → ℝ) (y : ℝ) :
      receiver (trialCells θ v) sourcePdf y 0 0 = nominalReceiver θ y :=
    congrFun (trial_post θ v) y
  simp only [phaseCost,actualL,fitted,payment,estimation,best,he,square,slab,
    effort,Flow.loss,Flow.density,zed,left,right,cut,val,trialCells,mul_zero,zero_mul,add_zero]

theorem receiver_at_one (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) (y : ℝ) :
    receiver (trialCells θ v) sourcePdf y 0 1 = weightedReceiver θ v T 0 y := by
  simp only [receiver,weightedReceiver,whole,linear,total,slab,onPath,inside,Flow.density,
    zed,val,left,right,cut,trialCells,raised,displaced,one_mul,zero_mul,mul_zero,sub_zero,add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr ?_
    intro x _
    ring
  · refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr ?_
    intro x _
    exact mul_comm _ _

theorem join_cost (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) :
    physicalF θ v T 0 = actualL θ v 1 := by
  unfold physicalF actualL fitted payment estimation best
  simp only [receiver_at_one θ v T,whole,square,slab,onPath,effort,Flow.loss,Flow.density,
    zed,val,left,right,cut,trialCells,raised,displaced,one_mul,zero_mul,mul_zero,sub_zero,add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr ?_
    intro x _
    exact mul_comm _ _
  · apply integral_congr_ae
    filter_upwards with y
    refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr ?_
    intro x _
    ring

end Wits.Gaussian.V13.FixedPath
