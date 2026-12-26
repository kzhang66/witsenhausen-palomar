/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABVariation
public import WitsBenchmark.V13EndPathXLink

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

theorem fine_pdf {c y : ℝ} (hc : |c| ≤ 49.4) (hy : |y-c| ≤ 1.34*0.000000035) :
    sourcePdf y ≤ 1.000001*sourcePdf c := by
  have hz : |y+c| ≤ 100 := by
    rw [show y+c = (y-c)+(c+c) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hy ((abs_add_le _ _).trans (add_le_add hc hc))).trans
      (by norm_num))
  let d := -(y^2/50)- -(c^2/50)
  have hh : d ≤ 0.0000001 := by
    refine (le_abs_self _).trans ?_
    rw [show d = -((y-c)*(y+c))/50 by unfold d;ring,abs_div,abs_neg,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<50)]
    linarith only [mul_le_mul hy hz (abs_nonneg _) (by norm_num)]
  have he : sourcePdf y = Real.exp d * sourcePdf c := by
    unfold d sourcePdf sourceShape
    rw [Real.exp_sub]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hh).trans
    ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)))
    (sourcePdf_pos _).le

theorem fine_length (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    phaseLength θ i ≤ 1.000001 * phaseLength pinned i := by
  have hall := (lengths (θ:=pinned) (by norm_num) i).1
  obtain ⟨hl,_⟩ := abs_le.mp (phase_switch_motion ht i.castSucc)
  obtain ⟨_,hu⟩ := abs_le.mp (phase_switch_motion ht i.succ)
  unfold phaseLength at hall ⊢
  linarith only [hall,hl,hu]

theorem fine_node (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    |nodePoint θ i j-nodePoint pinned i j| ≤ 1.34*0.000000035 := by
  rw [nodePoint,nodePoint,point_combo,point_combo]
  convert combo_abs (nodes_checked j).2.le (phase_switch_motion ht i.succ)
    (phase_switch_motion ht i.castSucc) using 2
  ring

theorem fine_weight (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    nodeWeight θ i j ≤ 1.00001*nodeWeight pinned i j := by
  have hc : |nodePoint pinned i j| ≤ 49.4 := by
    rw [nodePoint,funext switch_zero]
    exact point_radius (nodes_checked j).2.le i
  have hd := fine_pdf hc (fine_node ht i j)
  have hw := mul_le_mul (fine_length ht i) hd (sourcePdf_pos _).le
    (mul_nonneg (by norm_num) (width_pos (θ:=pinned) (by norm_num) i).le)
  have hn : 0 ≤ ruleCoeff j/2 := div_nonneg
    (lt_trans (by norm_num) (nodes_checked j).1).le (by norm_num)
  have he := mul_le_mul_of_nonneg_left hw hn
  have hp := node_positive (θ:=pinned) (by norm_num) i j
  unfold nodeWeight at hp ⊢
  linarith only [hp,he]

end Wits.Gaussian.V13.FixedPath
