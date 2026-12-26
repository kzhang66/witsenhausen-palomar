/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14PhaseMassChecked
public import WitsBenchmark.V13EndPathABChecked
public import WitsBenchmark.V13EndPathYNodeCap_T_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11

variable {θ z : ℝ} {v : Fin 14 → ℝ}

theorem sharper_ratio (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hz : |z| ≤ 1) (i : Fin 13) :
    sourceW (displaced θ v) i z/sourceW cutRef i z < 1.00465 := by
  obtain ⟨hx,hl⟩ := lifted_motion ht hv hz i
  have hd := exponent_motion (point_radius hz i) hx
  have hu : spanW (displaced θ v) i/spanW cutRef i ≤ 1+2*0.00200011/6.58 := by
    rw [div_le_iff₀ (nominal_width i)]
    have hc : 6.581 ≤ spanW cutRef i := (width_center i).1
    linarith only [(abs_le.mp hl).2,hc]
  have hy : Real.exp (-(pointW (displaced θ v) i z^2/50)- -(pointW cutRef i z^2/50)) ≤
      1/(1-50*0.00200011/25) :=
    (Real.exp_le_exp.mpr (abs_le.mp hd).2).trans
      (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  rw [exact_factor]
  exact lt_of_le_of_lt (mul_le_mul hu hy (Real.exp_pos _).le (by norm_num)) (by norm_num)

set_option maxHeartbeats 16000000 in
private theorem archived_node_cap : ∀ (i : Fin 13) (j : Fin 48),
    100465 * (lineMass (phaseLine i j) + 10261) * (massUnit160:ℤ) ≤
      100000 * (((upperMass i).getD j.val 0:ℕ):ℤ) * d430 := by
  decide +kernel

/-- At each of the 624 nodes the archived integer mass and its error
allowance fit inside the stored upper endpoint after displacement. -/
theorem nominal_node_cap (i : Fin 13) (j : Fin 48) :
    1.00465 * nodeWeight pinned i j ≤ barMass i j := by
  have he := (abs_le.mp (node_weight_error (θ:=pinned) (by norm_num) i j)).1
  rw [panelM,val430,eps430] at he
  have hh : 100465 * ((lineMass (phaseLine i j):ℝ) + 10261) * massUnit160 ≤
      100000 * (((upperMass i).getD j.val 0:ℕ):ℝ) * d430 := by
    exact_mod_cast archived_node_cap i j
  have hw : nodeWeight pinned i j ≤ ((lineMass (phaseLine i j):ℝ)+10261)/d430 := by
    rw [add_div]
    rw [← mul_div_assoc,mul_one] at he
    linarith only [he]
  refine (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 1.00465)).trans ?_
  rw [barMass,←mul_div_assoc,div_le_div_iff₀ d430_pos (by norm_num [massUnit160])]
  linarith only [hh]

theorem moved_node_cap (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) (j : Fin 48) :
    0 < moveM θ v (i,j) ∧ moveM θ v (i,j) ≤ barMass i j := by
  refine ⟨(moved_strip ht hv).positive (i,j), le_trans ?_ (nominal_node_cap i j)⟩
  have hp : 0 < sourceW cutRef i (ruleNode j) := by
    have := nominal_width i
    have := norm_pos
    unfold sourceW sourceShape
    positivity
  have hu := (div_lt_iff₀ hp).mp (sharper_ratio ht hv (nodes_checked j).2.le i)
  have hi : nodeWeight pinned i j = ruleCoeff j * sourceW cutRef i (ruleNode j) := by
    have hs : phaseCut pinned = cutRef := funext switch_zero
    simp only [nodeWeight,sourceW,sourcePdf,nodePoint,phaseLength,spanW,hs,mul_assoc]
  rw [hi,mul_left_comm (1.00465:ℝ)]
  exact mul_le_mul_of_nonneg_left hu.le ((by norm_num : (0:ℝ) ≤ 0.002).trans (nodes_checked j).1.le)


end Wits.Gaussian.V14.Phase
