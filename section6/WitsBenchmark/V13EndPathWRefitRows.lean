/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWIndividual
public import WitsBenchmark.V13EndPathWImplementation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}


theorem source_upper (x : ℝ) : sourcePdf x ≤ 0.08 := by
  rw [sourcePdf,sourceShape]
  have he : Real.exp (-(x^2/50)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity))
  exact (mul_le_of_le_one_right (div_nonneg norm_pos.le (by norm_num)) he).trans
    (by linarith [density_limit])

theorem small_weight (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    0 < nodeWeight θ i j ∧ nodeWeight θ i j ≤ 1 := by
  have hw := (grid_weight ht i j)
  have hh : ruleCoeff j ≤ 2.01 :=
    (le_abs_self _).trans ((Finset.single_le_sum (f:=fun k => |ruleCoeff k|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ j)).trans weights_norm)
  have hp := width_pos ht i
  exact ⟨mul_pos (lt_trans (by norm_num) hw) (sourcePdf_pos _),
    (mul_le_mul (mul_le_mul hh (div_le_div_of_nonneg_right (lengths ht i).2.le (by norm_num))
      (by positivity) (by norm_num)) (source_upper _) (sourcePdf_pos _).le
      (by norm_num)).trans (by norm_num)⟩

def factorGap (force : Bool) (θ u y : ℝ) :=
  rowPart force (fitted0 θ) u y-rowPart force (gridFit θ) u y

theorem part_gap (ht : |θ-pinned| ≤ 0.000000035) (hu : |u| ≤ 45)
    (hy : |y| ≤ 60) (force : Bool) :
    |factorGap force θ u y| ≤ gauss (y-u)*
      ((if force then 10^4 else 200)*|gridFit θ y-fitted0 θ y|) := by
  have he := factor_lipschitz hu hy (grid_fit_range ht y) (fitted_range ht y)
  rw [factorGap,abs_sub_comm,rowPart,rowPart,←sub_mul,abs_mul,abs_of_pos (bell_positive _),
    mul_comm]
  apply mul_le_mul_of_nonneg_left _ (bell_positive _).le
  cases force
  · exact he.2
  · exact he.1

theorem node_gap (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48)
    (hy : |y| ≤ 60) :
    nodeWeight θ i j * |factorGap true θ (nodeSignal θ i j) y| ≤ 10^4*(6/10^47) := by
  have hh := mul_le_mul_of_nonneg_left (part_gap ht (grid_amplitude ht i j).le hy true)
    (small_weight ht i j).1.le
  rw [←mul_assoc] at hh
  refine hh.trans ?_
  change singleDensity θ y i j*(10^4*|gridFit θ y-fitted0 θ y|) ≤ _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (retain_one ht y i j) (abs_nonneg _)).trans
      (refit_bound ht y).le) (by norm_num)

theorem cut_gap (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) (hy : |y| ≤ 60) :
    sourcePdf x*|factorGap false θ (realSignal θ i x) y| ≤ 200^2*(5.5/10^47) := by
  have hu : |realSignal θ i x| ≤ 45 :=
    (original_geometry ht (near_node ht i he).1).2.1.1.le.trans (by norm_num)
  have hh := mul_le_mul_of_nonneg_left (part_gap ht hu hy false) (sourcePdf_pos x).le
  rw [←mul_assoc] at hh
  refine hh.trans ?_
  simp only [Bool.false_eq_true,if_false]
  rw [mul_left_comm,pow_two,mul_assoc (200:ℝ) 200]
  exact mul_le_mul_of_nonneg_left (refit_cut ht i he hy).le (by norm_num : (0:ℝ) ≤ 200)

end Wits.Gaussian.V13.FixedPath
