/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapRisk

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {v : ℝ} {g G b j : ℕ} {h : ℝ → ℝ}

theorem sum_lower (hc : Continuous h) {n : ℕ}
    (he : ∀ j : ℕ, 180 ≤ j → j < 180+n → ∀ x ∈ Icc (tick j) (tick (j+1)),
      1 ≤ x*val (trace g G b j) → val (trace g G b j) ≤ v-h (v-x)) :
    val (∑ i ∈ Finset.range n, atom g G b (180+i)) ≤
      ∫ z in -tick (180+n)..-tick 180, integrand h v z := by
  have hi : Continuous (integrand h v) := by unfold integrand gaussianPDFReal;fun_prop
  induction n with
  | zero => simp [val]
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.add_succ,←intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable _ (-tick (180+n))) (hi.intervalIntegrable _ _)]
    rw [val,Nat.cast_add,add_div,add_comm]
    exact add_le_add (integral_panel hc (he (180+n) (by omega) (by omega)))
      (ih (fun j h₁ h₂ => he j h₁ (by omega)))

theorem risk_lower (hc : Continuous h)
    (hi : Integrable (fun z => (v-h (v+z))^2) (gaussianReal 0 1))
    (ht : test g G b)
    (he : ∀ j : ℕ, 180 ≤ j → j < 425 → ∀ x ∈ Icc (tick j) (tick (j+1)),
      1 ≤ x*val (trace g G b j) → val (trace g G b j) ≤ v-h (v-x)) :
    0.221 < R h v := by
  have hh := (total_lower ht).trans_le (sum_lower hc (n:=245) he)
  apply hh.trans_le
  apply le_trans _ (setIntegral_le_integral hi (s:=Ioc (-tick (180+245)) (-tick 180))
    (.of_forall fun _ => sq_nonneg _))
  rw [intervalIntegral.integral_of_le (by norm_num [tick]),
    ←integral_indicator measurableSet_Ioc,←integral_indicator measurableSet_Ioc,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with z
  simp only [integrand,smul_eq_mul,indicator]
  split <;> simp

end Gap

end Wits.Gaussian.V14.Outer
