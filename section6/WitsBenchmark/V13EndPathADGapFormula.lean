/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADAvg

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem gap60_eq (θ : ℝ) (q : Bool) (i : Fin 13) (x a : ℝ) :
    gap60 q θ i x = row0 q (fitted0 θ) a (cellSeries θ i x) -
      shortRow q (fitted0 θ) a (cellSeries θ i x) := by
  simp only [gap60,obsInt,active_is_row,obsMu,Bool.false_eq_true,if_true,if_false,
    real_row,shortRow,add_sub_add_left_eq_sub,intervalIntegral.integral_of_le
      (by norm_num : (-60:ℝ) ≤ 60)]

theorem source_test_split (θ : ℝ) (i : Fin 13) (x : ℝ) :
    sourceTest false (fitted0 θ) θ i x = body60 θ i x + bodyGap θ i x := by
  rw [bodyGap,gap60_eq θ true i x (argX θ i x)]
  simp only [sourceTest,Bool.false_eq_true,if_false,ampBody,rowG,body60,argW,argX,argE,
    row0,if_true]
  ring

theorem cost_term_split (ht : |θ-pinned| ≤ 0.004) (k : Fin 12) :
    costTerm false false θ k = seam60 θ k + seamGap θ k := by
  rw [seamGap,gap60_eq θ false k.castSucc 1 (seam θ k),
    gap60_eq θ false k.succ (-1) (seam θ k),←phase_cell_value ht,←phase_cell_value ht,
    (phase_endpoints θ k.castSucc).1,(phase_endpoints θ k.succ).2]
  simp only [costTerm,seam60,ampSeam,costJump,jump60,cutRow60,costEnd,Bool.false_eq_true,
    if_false,seam,show k.castSucc.succ = k.succ.castSucc by rfl]
  ring

theorem force0_split (ht : |θ-pinned| ≤ 0.004) :
    force0 θ = truncForce θ+tailSum θ := by
  have he (i : Fin 13) : referenceW (sourceTest false (fitted0 θ) θ i) =
      referenceW (body60 θ i) + referenceW (bodyGap θ i) := by
    have h := (bodyGap_cont ht i).1
    rw [←uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at h
    simp only [referenceW,source_test_split,intervalIntegral.integral_add
      ((body60_cont ht i).intervalIntegrable _ _) h.intervalIntegrable]
  simp only [force0,exactBody,totalCostTerm,seamSet,Bool.false_eq_true,if_false,he,
    cost_term_split ht,truncForce_identity ht,tailSum,Finset.sum_add_distrib]
  ring

end Wits.Gaussian.V13.FixedPath
