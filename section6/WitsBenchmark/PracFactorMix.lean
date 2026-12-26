/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCellFormula

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 5500
variable {s N i j : ℕ}

theorem amount_mono {v w : ℕ} (h : v ≤ w) : amount v ≤ amount w :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) unit_r.le

theorem exponent_bound (hs : s ≤ 200) (hi : i < N) :
    exp (dc (gap (s+1)) (gap s) (distanceCap (point N i) (point N (i+1)))) ≤
      amount (expUpper (exponentN s N i) (exponentD N)) := by
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 2*s+1 ≤ 32*1250)
    (top_limit hi)) (top_limit hi)
  have hn : 0 < N := by omega
  rw [touched hi]
  apply exp_upper
  · unfold exponentD;positivity
  unfold exponentD exponentN
  exact hh.trans (le_of_eq (by ring))

theorem first_factor (hs : 0 < s) :
    amount (unit*(s-1)^3/s^3) ≤ (gap (s-1)/gap s)^3 := by
  have hu := unit_r
  refine le_trans (div_le_div_of_nonneg_right (Numbers.division _ _
    (pow_pos hs 3)).1 hu.le) (le_of_eq ?_)
  rw [gap,gap]
  push_cast;field_simp

theorem second_factor (hs : 0 < s) {u : ℕ} (he : exp v ≤ amount u) :
    amount (unit*unit*(s+1)^3/(u*s^3)) ≤ endpoint (gap (s+1)) (gap s) v := by
  have hu := unit_r
  have hp := (Real.exp_pos v).trans_le he
  have hh : 0 < u := by
    by_contra! h
    simp [amount,Nat.eq_zero_of_le_zero h] at hp
  have ht := (Numbers.division (unit*unit*(s+1)^3) (u*s^3) (by positivity)).1
  rw [endpoint,Real.exp_neg,← div_eq_mul_inv]
  apply le_trans _ (div_le_div_of_nonneg_left (by unfold gap;positivity) (Real.exp_pos _) he)
  refine le_trans (div_le_div_of_nonneg_right ht hu.le) (le_of_eq ?_)
  unfold gap amount
  push_cast;field_simp

theorem mixed_factor (hs : 0 < s) (hS : s ≤ 200) (hi : i < N) :
    amount (factorM s N i) ≤ ratioMin (gap (s-1)) (gap (s+1)) (gap s)
      (distanceCap (point N i) (point N (i+1))) := by
  rw [factorM,ratioMin]
  refine le_min ((amount_mono (min_le_left _ _)).trans (first_factor hs)) ?_
  exact (amount_mono (min_le_right _ _)).trans (second_factor hs (exponent_bound hS hi))

end Wits.Gaussian.Local.Table
