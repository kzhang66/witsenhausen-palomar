/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYWeighted

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {A : Fin 11 → Fin 11 → ℝ} {b : Fin 11 → ℝ} {r : ℝ}

theorem upward_disk (hs : ∀ i j, A i j = A j i) (ha : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hb : ∀ i, 0 < b i) (hr : ∀ i, matvec11 A b i ≤ r*b i) (u : Fin 11 → ℝ) :
    quad11 A u ≤ r*∑ i, u i^2 := by
  let e := fun i j => A i j*b j*(u i^2/b i)
  have he (i j : Fin 11) : 2*(A i j*(u i*u j)) ≤ e i j + e j i := by
    unfold e
    by_cases hh : i = j
    · subst j
      rw [mul_assoc (A i i),mul_div_cancel₀ _ (hb i).ne']
      exact le_of_eq (by ring)
    rw [hs j i]
    have h₀ := mul_le_mul_of_nonneg_left (two_entry (u:=u i) (v:=u j) (hb i) (hb j)) (ha i j hh)
    linarith only [h₀]
  have ht : 2*quad11 A u ≤ (∑ i, ∑ j, e i j) + ∑ i, ∑ j, e j i := by
    rw [quad11,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => he i j)
  have hx : (∑ i, ∑ j, e j i) = ∑ i, ∑ j, e i j := Finset.sum_comm
  have hu : (∑ i, ∑ j, e i j) ≤ r*∑ i, u i^2 := row_square A b u r hb hr
  linarith only [ht,hx,hu]

theorem downward_disk (hs : ∀ i j, A i j = A j i) (ha : ∀ i j, i ≠ j → A i j ≤ 0)
    (hb : ∀ i, 0 < b i) (hr : ∀ i, r*b i ≤ matvec11 A b i) (u : Fin 11 → ℝ) :
    r*∑ i, u i^2 ≤ quad11 A u := by
  have he := upward_disk (A:=fun i j => -A i j) (r:=-r)
    (fun i j => congrArg Neg.neg (hs i j)) (fun i j h => neg_nonneg.mpr (ha i j h)) hb
    (by
      intro i
      simpa only [matvec11,neg_mul,Finset.sum_neg_distrib,neg_le_neg_iff] using
        (show -(matvec11 A b i) ≤ -(r*b i) from neg_le_neg (hr i))) u
  simpa only [quad11,neg_mul,Finset.sum_neg_distrib,neg_le_neg_iff] using he

end Wits.Gaussian.V13.FixedPath
