/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWBody
public import WitsBenchmark.V13EndPathWRelative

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


def seamSet (sq : Bool) : Finset (Fin 12) :=
  if sq then Finset.univ.filter (fun k => k.val+1 ≠ 7) else Finset.univ
def totalCostTerm (sq short : Bool) (θ : ℝ) :=
  ∑ k ∈ seamSet sq, costTerm sq short θ k
def force0 (θ : ℝ) := exactBody false θ+totalCostTerm false false θ
def sampledForce (θ : ℝ) := totalBody false true θ+totalCostTerm false true θ

theorem sum_switch_errors (ht : |θ-pinned| ≤ 0.000000035) (sq : Bool) :
    |totalCostTerm sq false θ-totalCostTerm sq true θ| ≤
      12*((if sq then 40000 else 1.34)*(576/10^42)) := by
  have hn : ((seamSet sq).card:ℝ) ≤ 12 := by
    have ha : (seamSet sq).card ≤ 12 := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (seamSet sq)
    exact_mod_cast ha
  have hp : 0 ≤ (if sq then (40000:ℝ) else 1.34)*(576/10^42) := by split <;> norm_num
  rw [totalCostTerm,totalCostTerm,←Finset.sum_sub_distrib]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le (seamSet sq) (fun k => costTerm sq false θ k-costTerm sq true θ k)) ?_
  refine le_trans (Finset.sum_le_sum fun k _ => cost_term_bound ht k sq) ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn hp

theorem residual_errors (ht : |θ-pinned| ≤ 0.000000035) :
    |exactBody true θ-totalBody true true θ| < 1/10^33 ∧
    |totalCostTerm true false θ-totalCostTerm true true θ| < 1/10^33 ∧
    |force0 θ-sampledForce θ| < 1/10^31 := by
  refine ⟨(total_body_error ht true).trans_lt (by norm_num),
    (sum_switch_errors ht true).trans_lt (by norm_num),?_⟩
  rw [force0,sampledForce,add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_le_add (total_body_error ht false)
    (sum_switch_errors ht false)).trans_lt (by norm_num))

end Wits.Gaussian.V13.FixedPath
