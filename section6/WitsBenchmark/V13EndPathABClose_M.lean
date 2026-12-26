/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathABInterior

@[expose] public section

/-! ### V13EndPathABClose -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Complex (I)
variable {ι : Type} [Fintype ι] {m U : ι → ℝ}
variable {x t y u w a b c l r : ℝ} {z : ℂ}
theorem sharp_resolution (ht : |θ-pinned| ≤ 0.000000035)
    (hx : x ∈ phaseCell θ i) : ∃ j, |x-nodePoint θ i j| < 0.48 := by
  let f := nodePoint θ i
  have hp := width_pos ht i
  have hu := (lengths ht i).2
  have he (j : Fin 48) : f j-phaseCut θ i.castSucc =
      phaseLength θ i/2*(ruleNode j+1) := (point_identity _ _ _).1
  have hb (j : Fin 48) : phaseCut θ i.succ-f j =
      phaseLength θ i/2*(1-ruleNode j) := (point_identity _ _ _).2
  by_cases hl : x ≤ f 0
  · refine ⟨0,?_⟩
    change |x-f 0| < 0.48
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    have hn := extreme_nodes.1
    rw [sub_neg_eq_add] at hn
    have hh := mul_le_mul_of_nonneg_left hn.le hp.le
    linarith only [hh,hx.1,hu,he 0]
  by_cases hr : f 47 ≤ x
  · refine ⟨47,?_⟩
    change |x-f 47| < 0.48
    rw [abs_of_nonneg (sub_nonneg.mpr hr)]
    have hh := mul_le_mul_of_nonneg_left extreme_nodes.2.le hp.le
    linarith only [hh,hx.2,hu,hb 47]
  obtain ⟨j,hj,hk⟩ := cross_nodes (n:=46) f (le_of_not_ge hl) (le_of_not_ge hr)
  refine ⟨j.castSucc,?_⟩
  change |x-f j.castSucc| < 0.48
  rw [abs_of_nonneg (sub_nonneg.mpr hj)]
  have hh := mul_le_mul_of_nonneg_left (rule_steps j).2.le hp.le
  linarith only [he j.castSucc,he j.succ,hk,hh,hu]


theorem moved_resolution (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 44) : ∃ i j, |y-moveX θ v i j| < 0.5 ∧ |y-moveU θ v (i,j)| < 5.06 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hy
  obtain ⟨i,hi⟩ := cross_nodes (n:=12) (phaseCut θ)
    (show phaseCut θ 0 ≤ y by linarith only [hl,(anchored_switches θ).1])
    (show y ≤ phaseCut θ 13 by linarith only [hr,(anchored_switches θ).2.1])
  obtain ⟨j,hj⟩ := sharp_resolution ht hi
  have hd := node_drift θ hv i j
  rw [abs_sub_comm] at hd
  have hx : |y-moveX θ v i j| < 0.5 := (abs_sub_le _ (nodePoint θ i j) _).trans_lt
    ((add_le_add hj.le hd).trans_lt (by norm_num))
  refine ⟨i,j,hx,(abs_sub_le _ (moveX θ v i j) _).trans_lt ?_⟩
  rw [abs_sub_comm (moveX θ v i j)]
  linarith only [hx,(moved_limits ht hv i j).2.2]

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathABTotal -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Complex (I)
variable {ι : Type} [Fintype ι] {m U : ι → ℝ}
variable {x t y u w a b c l r : ℝ} {z : ℂ}

theorem moved_mass_cap (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) :
    ∑ j, moveM θ v (i,j) ≤ 1.0047*(4*(hiN i:ℝ)/(50*unitsH)+1/10^47) := by
  have he := (abs_lt.mp (nominal_mass_error i)).2
  have hg := mass_cap i ((true_bounds (t:=cutRef) (fun _ => by norm_num) i).2)
  have hu : discreteW (sourceW cutRef i) ≤ 4*(hiN i:ℝ)/(50*unitsH)+1/10^47 := by
    linarith only [he,hg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num))
  rw [discreteW,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hp : 0 < sourceW cutRef i (ruleNode j) := by
    have := nominal_width i
    have := norm_pos
    unfold sourceW sourceShape
    positivity
  have hx := (div_lt_iff₀ hp).mp (source_ratio ht hv (nodes_checked j).2.le i).2
  rw [moveM,mul_left_comm (1.0047:ℝ)]
  exact mul_le_mul_of_nonneg_left hx.le ((by norm_num : (0:ℝ) ≤ 0.002).trans (nodes_checked j).1.le)

theorem hi_total : ∑ i, (hiN i:ℝ) ≤ 20*(unitsH:ℝ) := by
  have h : ∑ i, hiN i ≤ 20*unitsH := by norm_num [hiN,unitsH,Fin.sum_univ_succ]
  exact_mod_cast h

theorem moved_mass (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002) :
    ∑ p, moveM θ v p ≤ 5 := by
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun i _ => moved_mass_cap ht hv i).trans ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hh := hi_total
  norm_num [unitsH] at hh ⊢
  linarith only [hh]

theorem move_identity (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (j : Fin 48) :
    moveM θ v (i,j) = ruleCoeff j*(spanW (displaced θ v) i/2)*sourcePdf (moveX θ v i j) := by
  simp only [moveM,moveX,sourcePdf,sourceW,mul_assoc]

theorem move_lower (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) (j : Fin 48) :
    0.00657 < ruleCoeff j*(spanW (displaced θ v) i/2) := by
  have hh : 6.57 < spanW (displaced θ v) i := by
    have hw := (lengths ht i).1
    unfold phaseLength at hw
    unfold spanW displaced
    linarith [(abs_le.mp (hv i.castSucc)).2,(abs_le.mp (hv i.succ)).1]
  nlinarith only [hh,(nodes_checked j).1]

end Wits.Gaussian.V13.FixedPath
end
end
