/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADGap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem bodyGap_limit (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    |bodyGapRate θ i x| ≤ 4/10^39 := by
  have ha := ampBody_bounds ht hx i
  rw [bodyGapRate]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add
    (mul_le_mul ha.2 (obs_truncation ht hx true i) (abs_nonneg _) (by norm_num))
    (mul_le_mul ha.1 (obs_rate_truncation ht hx true i) (abs_nonneg _) (by norm_num))).trans
    (by norm_num)

theorem seamGap_limit (ht : |θ-pinned| ≤ 0.004) (k : Fin 12) :
    |seamGapRate θ k| ≤ 3/10^39 := by
  have ha := ampSeam_bounds ht k
  have h₁ : |gap60 false θ k.castSucc 1-gap60 false θ k.succ (-1)| ≤ 2/10^42 :=
    (abs_sub _ _).trans ((add_le_add
      (obs_truncation ht (by norm_num : |(1:ℝ)| ≤ 1) false k.castSucc)
      (obs_truncation ht (by norm_num : |(-1:ℝ)| ≤ 1) false k.succ)).trans (by norm_num))
  have h₂ : |rate60 false θ k.castSucc 1-rate60 false θ k.succ (-1)| ≤ 2/10^39 :=
    (abs_sub _ _).trans ((add_le_add
      (obs_rate_truncation ht (by norm_num : |(1:ℝ)| ≤ 1) false k.castSucc)
      (obs_rate_truncation ht (by norm_num : |(-1:ℝ)| ≤ 1) false k.succ)).trans (by norm_num))
  rw [seamGapRate]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add
    (mul_le_mul ha.2 h₁ (abs_nonneg _) (by norm_num))
    (mul_le_mul ha.1 h₂ (abs_nonneg _) (by norm_num))).trans (by norm_num)

def dTail (t : ℝ) := (∑ i, referenceW (bodyGapRate t i)) + ∑ k, seamGapRate t k

theorem dTail_bound (ht : |θ-pinned| ≤ 0.004) : |dTail θ| ≤ 14/10^38 := by
  have hi (i : Fin 13) : |referenceW (bodyGapRate θ i)| ≤ 8/10^39 := by
    rw [referenceW,←Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=4/10^39) ?_).trans (by norm_num)
    intro x hx
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
    exact (Real.norm_eq_abs _).le.trans (bodyGap_limit ht (abs_le.mpr ⟨hx.1.le,hx.2⟩) i)
  rw [dTail]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  refine (add_le_add (Finset.sum_le_sum fun i _ => hi i)
    (Finset.sum_le_sum fun k _ => seamGap_limit ht k)).trans ?_
  norm_num

end Wits.Gaussian.V13.FixedPath
