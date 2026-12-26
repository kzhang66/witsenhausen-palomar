/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP52Strip
public import WitsBenchmark.CP52OuterAll_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.WideSample
open Parameters V11 Flow
set_option maxRecDepth 24000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false

variable {θ x y u : ℝ}

theorem point_shift (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (j : Fin 48) :
    |nodePoint θ i j-nodePoint pinned i j| ≤ 0.00536 := by
  have hh := (phase_changes (disk_real ht) (nodes_checked j).2.le i).1
  rw [diskNode_real,diskNode_real,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  rw [nodePoint,nodePoint]
  linarith only [hh,disk_real ht]

theorem source_ratio_small (hx : |x| ≤ 50) (hy : |y| ≤ 50) (h : |x-y| ≤ 0.00536) :
    sourcePdf x ≤ 1.1*sourcePdf y := by
  have ht : |x+y| ≤ 100 := (abs_add_le _ _).trans ((add_le_add hx hy).trans (by norm_num))
  have hq : |(x-y)*(x+y)| ≤ 0.00536*100 := by
    rw [abs_mul];exact mul_le_mul h ht (abs_nonneg _) (by norm_num)
  have he : Real.exp 0.011 ≤ 1.1 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hd : -(x^2/50) ≤ 0.011 + -(y^2/50) := by linarith only [(abs_le.mp hq).1]
  rw [sourcePdf,sourcePdf,sourceShape,sourceShape,mul_left_comm (1.1:ℝ)]
  refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hd).trans ?_)
    (div_nonneg norm_pos.le (by norm_num))
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le

theorem weight_ratio_full (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (j : Fin 48) :
    nodeWeight θ i j ≤ 2*nodeWeight pinned i j := by
  have hp : |pinned-pinned| ≤ 0.004 := by norm_num
  have ht' := (wide_cell_radius ht (wide_phase_point ht i (nodes_checked j).2.le)).le
  have hp' := (wide_cell_radius hp (wide_phase_point hp i (nodes_checked j).2.le)).le
  have he := source_ratio_small ht' hp' (point_shift ht i j)
  have hc : 0 ≤ ruleCoeff j := (by norm_num : (0:ℝ) ≤ 0.002).trans (nodes_checked j).1.le
  have hg := mul_le_mul_of_nonneg_left he (le_trans (by norm_num) (wide_grid_weight ht i j).le)
  refine hg.trans ?_
  rw [nodeWeight,←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sourcePdf_pos _).le
  rw [mul_assoc,mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hc
  linarith only [(length_full ht i).2,(length_full hp i).1]

theorem mass_full (ht : |θ-pinned| ≤ 0.004) : ∑ p, moveM θ 0 p ≤ 5 := by
  have hc (i : Fin 13) :
      ∑ j, moveM θ 0 (i,j) ≤ 2*(1.0047*(4*(hiN i:ℝ)/(50*unitsH)+1/10^47)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (moved_mass_cap phase_origin (v:=0) (fun _ => by norm_num) i) (by norm_num))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [(move_nominal θ i j).1,(move_nominal pinned i j).1]
    exact weight_ratio_full ht i j
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun i _ => hc i).trans ?_
  rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hh := hi_total
  norm_num [unitsH] at hh ⊢
  linarith only [hh]

theorem full_actual_nominal (ht : |θ-pinned| ≤ 0.004) :
    StripData (moveM θ 0) (moveU θ 0) where
  positive := by
    rintro ⟨i,j⟩
    rw [(move_nominal θ i j).1]
    exact wide_node_positive ht i j
  total := mass_full ht
  limits := by
    rintro ⟨i,j⟩
    rw [(move_nominal θ i j).2]
    exact (wide_grid_amplitude ht i j).le
  witness := by
    intro y hy
    obtain ⟨i,j,he⟩ := wide_central_signal ht hy
    refine ⟨(i,j),?_⟩
    rw [(move_nominal θ i j).1,(move_nominal θ i j).2,show (-80:ℝ) = -(59+21) by norm_num]
    exact wide_signal_contribution ht y 21 (by nlinarith only [(abs_lt.mp he).1,(abs_lt.mp he).2])

theorem full_nominal_strip (ht : |θ-pinned| ≤ 0.004) : StripRows θ := by
  intro q u hu
  refine ⟨_,_,strip_band (full_actual_nominal ht) hu q,?_⟩
  intro y
  rw [stripRow,receiver_real_line,part_cast,integrandC]

theorem full_phase_grid_exact (ht : |θ-pinned| ≤ 0.004) : Observed135 θ :=
  wide_observed135_of_strip ht (full_nominal_strip ht)

theorem full_row430 (ht : |θ-pinned| ≤ 0.004) (q : Bool) (hx : |x| ≤ 50) (hu : |u| ≤ 45) :
    |val430 (row430 q θ x u)-shortRow q (gridFit θ) x u| ≤ 5e-25 :=
  (abs_sub_le _ (mesh135 q θ x u) _).trans
    ((add_le_add (wide_row_budget ht q hx hu).le
      (full_phase_grid_exact ht q _ _ hx hu)).trans (by norm_num))

theorem full_slope430 (ht : |θ-pinned| ≤ 0.004) (x : ℝ) (hu : |u| ≤ 45) :
    |(val430 (row430 true θ 0 u)-0.04*x)-shortRow true (gridFit θ) x u| ≤ 5e-25 := by
  have he : shortRow true (gridFit θ) x u = shortRow true (gridFit θ) 0 u - 0.04*x := by
    simp only [shortRow,if_true]
    ring
  rw [he,sub_sub_sub_cancel_right]
  exact full_row430 ht _ (by norm_num) hu

end Wits.Gaussian.V13.FixedPath.WideSample
end
