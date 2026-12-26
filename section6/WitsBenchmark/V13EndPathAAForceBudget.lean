/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAAForce

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

theorem body430_bound (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ)
    (i : Fin 13) (j : Fin 48) :
    |reducedBody θ i j-bodyTerm false true θ i j| ≤
      2*10^10*eps430+nodeWeight θ i j*(8/10^24) := by
  have hx : |nodePoint θ i j| ≤ 50 := (cell_radius ht (phase_point ht i (nodes_checked j).2.le)).le
  have hb : |meshG θ i j| ≤ 20000 :=
    (short_range (measurable_grid θ) (grid_fit_range ht) (grid_amplitude ht i j).le hx true).le.trans
    (by norm_num)
  have hz : ‖(ruleNode j:ℂ)‖ ≤ 3.5 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (nodes_checked j).2.le.trans (by norm_num)
  have hl : |nodeEll θ i j| ≤ 4 := (Complex.abs_re_le_norm _).trans
    (ell_limit (ht.trans (by norm_num)) hz i).le
  have hh := weighted_product (node_positive ht i j).le (node_bounded ht i j) hl hb
    ((g430_short ht ho i j).trans (by norm_num)) (node_weight_error ht i j)
  rw [reducedBody,show bodyTerm false true θ i j =
      2*(meshG θ i j*nodeWeight θ i j*nodeEll θ i j) by simp [bodyTerm,evalG];ring,
    ←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hh]

theorem seam430_bound (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ) (k : Fin 12) :
    |reducedSeam θ k-costTerm false true θ k| ≤ 5/10^24 := by
  have hx := (at_seam430 ht k.castSucc (x:=seam θ k) (Or.inr rfl)).1
  have hl := (seam_speed ht k).2.le.trans (by norm_num : (1.34:ℝ) ≤ 4)
  have hw := (phase_source hx).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (1026:ℝ) ≤ 10261) eps430_pos.le)
  have hu := (source_upper (seam θ k)).trans (by norm_num : (0.08:ℝ) ≤ 1)
  have hh := weighted_product (sourcePdf_pos _).le hu hl (delta_bound ht k true)
    (jump430_short ht ho k).le hw
  rw [reducedSeam,show costTerm false true θ k =
      costJump true θ k*sourcePdf (seam θ k)*cutSpeed θ k by simp [costTerm];ring]
  linarith only [hh,hu,eps430_tiny]

theorem body430_total (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ) :
    |(∑ i, ∑ j, reducedBody θ i j)-totalBody false true θ| ≤ 8/10^23 := by
  rw [totalBody,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (i : Fin 13) :
      |(∑ j, reducedBody θ i j)-∑ j, bodyTerm false true θ i j| ≤
      ∑ j, (2*10^10*eps430+nodeWeight θ i j*(8/10^24)) := by
    rw [←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => body430_bound ht ho i j)
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  norm_num
  linarith only [phase_total ht,eps430_tiny]

theorem force430_budget (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ) :
    |val430 (force430 θ)-force0 θ| < 1/10^21 := by
  have h1 : |(∑ k, reducedSeam θ k)-totalCostTerm false true θ| ≤ 12*(5/10^24) := by
    simp only [totalCostTerm,seamSet,Bool.false_eq_true,if_false,←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ =>
      seam430_bound ht ho k).trans (by norm_num))
  have h2 : |reducedForce θ-sampledForce θ| ≤ 8/10^23+12*(5/10^24) := by
    rw [reducedForce,sampledForce,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (body430_total ht ho) h1)
  rw [force_exact]
  refine (abs_sub_le _ (reducedForce θ) _).trans_lt ((add_le_add (phase_width _) ((abs_sub_le _
    (sampledForce θ) _).trans (add_le_add h2 le_rfl))).trans_lt ?_)
  rw [abs_sub_comm (sampledForce θ)]
  linarith only [(full_refit_statement ht).2.2.2,eps430_tiny]

end Wits.Gaussian.V13.FixedPath
