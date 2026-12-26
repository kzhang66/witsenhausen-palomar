/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseContinuous
public import WitsBenchmark.V14PhaseEllipseStripWeighted

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ y c : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

theorem real_bulk_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (y : ℝ) : ∑ i, |exactBulk θ v y i| ≤ bulkMax y := by
  have hp := positive_density ht hv y
  have hh : ∀ u, |u| ≤ 45 → |drow y (fitted θ v y) u| ≤ 1+252*widthY y := by
    intro u hu
    have he := d_bound (h:=fitted θ v y) (z:=y) (by
      rw [Complex.norm_real,Real.norm_eq_abs]
      linarith only [true_bound ht hv y]) (by norm_num) hu
    rw [←Complex.ofReal_sub,←Complex.ofReal_sub,←Complex.ofReal_mul,←Complex.ofReal_one,
      ←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re] at he
    exact he
  simp_rw [exactBulk,abs_div,abs_of_pos hp]
  rw [←Finset.sum_div,div_le_iff₀ hp]
  refine le_trans (Finset.sum_le_sum fun i _ =>
    filtered_size ht hv (g:=drow y (fitted θ v y)) (by unfold drow;fun_prop) hh i y) ?_
  rw [←Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ hp.le
  rw [bulkMax,le_div_iff₀ (by norm_num : (0:ℝ) < 0.22)]
  linarith only [width_min y]

theorem real_edge_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (he : edgeOf θ v i c) (y : ℝ) :
    |exactEdge θ v y c i| ≤ edgeMax y := by
  have hu : |raised θ v i c| ≤ 45 :=
    (displaced_geometry ht hv (edge_node ht hv he).1).2.1.le.trans (by norm_num)
  have hh := (abs_sub _ _).trans (add_le_add hu (true_bound ht hv y))
  have hp := positive_density ht hv y
  have hd := damp_pos y
  rw [exactEdge,V13.Flow.E,mul_comm (_ - fitted _ _ _) (gauss _),←mul_assoc,abs_div,abs_of_pos hp,
    abs_mul,abs_of_pos (mul_pos (sourcePdf_pos _) (gauss_pos _)),div_le_iff₀ hp]
  refine (mul_le_mul (edge_ratios ht hv he y).1 hh (abs_nonneg _) (by positivity)).trans ?_
  rw [edgeMax,div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ)<0.22)]
  linarith only [mul_pos hd hp]

theorem trueH_size (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (y : ℝ) (i : Fin 13) (k : Fin 11) : |trueH θ v y i k| ≤ columnMax y := by
  obtain ⟨ha,hb⟩ := incident_pair θ v k
  rw [←Real.norm_eq_abs,←Complex.norm_real]
  let j := adjacent k
  let c := displaced θ v (freeIndex k)
  have h : (trueH θ v y i k:ℂ) = cColumn (fun l => (qLift l k-qLift i k)/lam k)
      (fun l => exactBulk θ v y l) (lam k)⁻¹ (exactEdge θ v y c j.castSucc)
      (exactEdge θ v y c j.succ) := by
    simp only [trueH,column,cColumn,j,c,Complex.ofReal_add,Complex.ofReal_sum,
      Complex.ofReal_mul,Complex.ofReal_sub]
  rw [h]
  refine cColumn_bound ?_ ?_ ?_ ?_ ?_
  · intro l
    rw [abs_div,abs_of_pos (lam_pos k)]
    exact (lift_difference _ _ _).le
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using real_bulk_size ht hv y
  · rw [abs_of_pos (inv_pos.mpr (lam_pos k))]
    exact (moved_cut_box ht hv k).2.1.le
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using real_edge_size ht hv ha y
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using real_edge_size ht hv hb y

end Ellipse

end Wits.Gaussian.V14.Phase
