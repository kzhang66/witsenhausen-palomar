/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADChain

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem flux_continuity (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    ContinuousOn (fluxSlope θ i) (Icc (-1:ℝ) 1) := by
  have h := price_regular ht i
  have hm : Continuous (rateW θ i) := rateW_cont continuous_const continuous_id i
  have hx : Continuous (argX θ i) := argX_cont continuous_const continuous_id i
  have hv : Continuous (argV θ i) := argV_cont continuous_const continuous_id i
  have hz : Continuous (argZ θ i) :=
    Complex.continuous_re.comp ((slope_analytic θ i).continuous.comp Complex.continuous_ofReal)
  have hs : ContinuousOn (spaceRate θ i) (Icc (-1:ℝ) 1) :=
    ((continuousOn_const.mul h.2.1).mul hz.continuousOn).sub
      ((continuous_const.mul ((series_cont θ i).sub hx)).mul continuous_const).continuousOn
  exact (hm.continuousOn.mul h.1).add ((hv.mul (sourcePdf_cont.comp hx)).continuousOn.mul hs)

theorem edge_flux (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    referenceW (fluxSlope θ i) =
      argB θ i.succ*(sourcePdf (phaseCut θ i.succ)*costEnd false θ i (phaseCut θ i.succ)) -
      argB θ i.castSucc*(sourcePdf (phaseCut θ i.castSucc)*costEnd false θ i
        (phaseCut θ i.castSucc)) := by
  have h := flux_continuity ht i
  rw [←uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at h
  rw [referenceW,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => flux_phase_diff ht i x) h.intervalIntegrable]
  simp only [fluxPhase,nominalPrice,←phase_cell_value ht,argX,(phase_endpoints θ i).1,
    (phase_endpoints θ i).2,(argV_ends θ i).1,(argV_ends θ i).2,costEnd,
    Bool.false_eq_true,if_false,row0,mul_assoc]

theorem all_flux (ht : |θ-pinned| ≤ 0.004) :
    ∑ i, referenceW (fluxSlope θ i) = totalCostTerm false false θ := by
  let P (i : Fin 13) (x : ℝ) := sourcePdf x*costEnd false θ i x
  have hh := join_sum (trial_joined (argB_ends θ).1 (argB_ends θ).2.1 θ) P 0
  simp only [left,right,cut,trialCells,zero_mul,add_zero] at hh
  simp only [edge_flux ht,totalCostTerm,seamSet,Bool.false_eq_true,if_false]
  refine hh.trans (Finset.sum_congr rfl fun k _ => ?_)
  simp only [P,costTerm,costJump,seam,cutSpeed,argB,Bool.false_eq_true,if_false]
  ring

end Wits.Gaussian.V13.FixedPath
