/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWAtSwitches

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


def evalG (short : Bool) (θ : ℝ) (i : Fin 13) (j : Fin 48) :=
  if short then meshG θ i j else fullG θ i j
def nodeEll (θ : ℝ) (i : Fin 13) (j : Fin 48) := (ell i θ (ruleNode j)).re
def bodyTerm (sq short : Bool) (θ : ℝ) (i : Fin 13) (j : Fin 48) :=
  nodeWeight θ i j*(if sq then (evalG short θ i j)^2
    else 2*evalG short θ i j*nodeEll θ i j)
def totalBody (sq short : Bool) (θ : ℝ) := ∑ i, ∑ j, bodyTerm sq short θ i j
def exactBody (sq : Bool) (θ : ℝ) :=
  ∑ i, referenceW (sourceTest sq (fitted0 θ) θ i)

theorem full_factor (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    fullG θ i j = rowG (fitted0 θ) θ i (ruleNode j) := by
  rw [fullG,nodeSignal,nodePoint,from_cell ht]
  rfl

theorem body_identity (ht : |θ-pinned| ≤ 0.000000035) (sq : Bool) :
    totalBody sq false θ = ∑ i, discreteW (sourceTest sq (fitted0 θ) θ i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [bodyTerm,evalG,Bool.false_eq_true,if_false,full_factor ht,nodeWeight,
    sourceTest,sourceW,phaseLength,spanW,sourcePdf,nodePoint,nodeEll,mul_assoc]

theorem body_quad (ht : |θ-pinned| ≤ 0.000000035) (sq : Bool) :
    |totalBody sq false θ-exactBody sq θ| < 3/10^39 := by
  rw [body_identity ht,exactBody,←Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ?_ (both_receivers ht sq).1
  simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i =>
    discreteW (sourceTest sq (fitted0 θ) θ i)-referenceW (sourceTest sq (fitted0 θ) θ i))

theorem body_jump (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) (sq : Bool) :
    |bodyTerm sq false θ i j-bodyTerm sq true θ i j| ≤
      (if sq then 20000 else 8)*(73/10^42) := by
  have hu := (grid_amplitude ht i j).le
  have hx : |nodePoint θ i j| ≤ 50 := (cell_radius ht (phase_point ht i (nodes_checked j).2.le)).le
  have ha : |fullG θ i j| ≤ 9700 := real_row_range (fitted_range ht) hu hx true
  have hb : |meshG θ i j| < 10^4 :=
    short_range (measurable_grid θ) (grid_fit_range ht) hu hx true
  have hz : ‖(ruleNode j:ℂ)‖ ≤ 3.5 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (nodes_checked j).2.le.trans (by norm_num)
  have hl : |nodeEll θ i j| < 4 := (Complex.abs_re_le_norm _).trans_lt
    (ell_limit (ht.trans (by norm_num)) hz i)
  rw [bodyTerm,bodyTerm,←mul_sub,abs_mul,abs_of_pos (small_weight ht i j).1]
  have he := grid_error ht i j
  cases sq
  · simp only [evalG,Bool.false_eq_true,if_false,if_true,←sub_mul,←mul_sub,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    convert mul_le_mul (show 2*|nodeEll θ i j| ≤ 8 by linarith) he
      (mul_nonneg (small_weight ht i j).1.le (abs_nonneg _)) (by norm_num) using 1
    ring
  · simp only [evalG,Bool.false_eq_true,if_false,if_true,sq_sub_sq,abs_mul]
    rw [mul_left_comm]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith : |fullG θ i j|+|meshG θ i j| ≤ 20000))
      he (mul_nonneg (small_weight ht i j).1.le (abs_nonneg _)) (by norm_num)

theorem total_body_error (ht : |θ-pinned| ≤ 0.000000035) (sq : Bool) :
    |exactBody sq θ-totalBody sq true θ| ≤
    3/10^39 + (13*48)*((if sq then 20000 else 8)*(73/10^42)) := by
  refine (abs_sub_le _ (totalBody sq false θ) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm];exact (body_quad ht sq).le
  rw [totalBody,totalBody,←Finset.sum_sub_distrib,mul_assoc]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun i => (∑ j, bodyTerm sq false θ i j)-(∑ j, bodyTerm sq true θ i j))) ?_
  rw [show (13:ℝ)=↑(Finset.univ : Finset (Fin 13)).card by simp,←nsmul_eq_mul,
    ←Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←Finset.sum_sub_distrib,show (48:ℝ)=↑(Finset.univ : Finset (Fin 48)).card by simp,
    ←nsmul_eq_mul,←Finset.sum_const]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun j => bodyTerm sq false θ i j-bodyTerm sq true θ i j)) ?_
  exact Finset.sum_le_sum fun j _ => body_jump ht i j sq

end Wits.Gaussian.V13.FixedPath
