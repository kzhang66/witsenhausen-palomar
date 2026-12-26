/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseVelocity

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

theorem bulk_linear (v : Fin 14 → ℝ) (i : Fin 13) (b : Fin 13 → ℝ) :
    (∑ k, scaledVel v k * ∑ l, (qLift l k-qLift i k)/lam k*b l) =
    ∑ l, (lifted v l-lifted v i)*b l := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [lift_decompose,lift_decompose,←Finset.sum_sub_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [unitLift,unitLift,sub_div]
  ring

theorem edge_linear (v : Fin 14 → ℝ) (h₇ : v 7 = 0) (b : Fin 12 → ℝ) :
    (∑ k, scaledVel v k * ((lam k)⁻¹*b (adjacent k))) =
    ∑ j, v j.succ.castSucc*b j := by
  rw [Fin.sum_univ_succAbove (fun j : Fin 12 => v j.succ.castSucc * b j) (6:Fin 12)]
  have hh : v (6:Fin 12).succ.castSucc = 0 := h₇
  rw [hh,zero_mul,zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(free_cover k).2.2,scaledVel,adjacent]
  have hp := (lam_pos k).ne'
  field_simp

theorem column_linear (θ : ℝ) (v w : Fin 14 → ℝ) (h₇ : v 7 = 0)
    (b : Fin 13 → ℝ) (e : ℝ → Fin 13 → ℝ) (i : Fin 13) :
    (∑ k, scaledVel v k * column θ w b e i k) =
    (∑ l, (lifted v l-lifted v i)*b l) +
      ∑ j : Fin 12, v j.succ.castSucc *
       (e (displaced θ w j.succ.castSucc) j.castSucc -
        e (displaced θ w j.succ.castSucc) j.succ) := by
  let f (j : Fin 12) := e (displaced θ w j.succ.castSucc) j.castSucc -
        e (displaced θ w j.succ.castSucc) j.succ
  simp only [column,mul_add,Finset.sum_add_distrib,bulk_linear]
  congr 1
  refine Eq.trans ?_ (edge_linear v h₇ f)
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [f,adjacent,(free_cover k).2.2]

/-- The continuous quantities to which the mesh rows are compared
are the columns of the actual receiver derivative. -/
theorem Hrow_columns (θ : ℝ) (v : Fin 14 → ℝ) (h₇ : v 7 = 0)
    (y t : ℝ) (i : Fin 13) :
    Hrow (n:=12) (trialCells θ v) sourcePdf y (lifted v i) t =
      ∑ k, scaledVel v k * trueH θ (along v t) y i k := by
  unfold trueH
  rw [column_linear θ v _ h₇,Hrow]
  have hl (l : Fin 13) : left (trialCells θ v l) t = displaced θ (along v t) l.castSucc := rfl
  have hr (l : Fin 13) : right (trialCells θ v l) t = displaced θ (along v t) l.succ := rfl
  have hq (l : Fin 13) : (trialCells θ v l).q = lifted v l := rfl
  have hv (l : Fin 13) : (trialCells θ v l).vl = v l.castSucc := rfl
  rw [trial_receiver θ v t y,trial_density θ v t y]
  simp only [jumpE,hl,hr,hq,hv,trial_value,add_div,Finset.sum_div]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun l _ => ?_
    simp only [exactBulk,filtered,sourceIntegral,drow_identity,←mul_div_assoc]
    refine congrArg (fun a => (lifted v l-lifted v i)*a/density θ (along v t) y)
      (intervalIntegral.integral_congr ?_)
    intro x _
    exact mul_comm _ _
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold exactEdge
  ring

end Ellipse

end Wits.Gaussian.V14.Phase
