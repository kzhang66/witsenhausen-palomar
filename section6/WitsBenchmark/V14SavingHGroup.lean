/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHLimits
public import WitsBenchmark.V14SavingHTerm
public import WitsBenchmark.V14SavingTrialSum

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

variable {j w e h n i t : ℕ}

theorem packet_fee (hi : e+h*t ≤ i) (hi' : i < e+h*t+h) :
    readQ (harmonicTerm j w e h t) ≤ short (step (j+1)) (payment w) i := by
  have h₁ := pair_floor 0 hi hi'
  have h₂ := pair_floor (5*(j+1)) hi hi'
  rw [Nat.cast_zero,zero_div] at h₁
  rw [show ((5*(j+1):ℕ):ℝ)/500 = step (j+1) by unfold step;push_cast;ring] at h₂
  exact (int_harm _ _ _).trans
    (Charge.harmonic_mono (qnn _) (mul_nonneg (by unfold payment;positivity) (qnn _)) h₁
      (mul_le_mul_of_nonneg_left h₂ (by unfold payment;positivity)))

theorem grouped_price (j w e h n : ℕ) :
    (h:ℝ)*readQ (blockTotal (harmonicTerm j w e h) n) ≤
      ∑ i ∈ Finset.range (e+h*n), short (step (j+1)) (payment w) i := by
  induction n with
  | zero =>
    simp only [blockTotal,readQ,Nat.cast_zero,zero_div,mul_zero]
    exact Finset.sum_nonneg fun i _ => all_pos _ _ _
  | succ n ih =>
    rw [blockTotal,read_add,mul_add,Nat.mul_succ,← Nat.add_assoc,Finset.sum_range_add]
    apply add_le_add ih
    rw [← nsmul_eq_mul,← Finset.card_range h,← Finset.sum_const,Finset.card_range]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    apply packet_fee <;> omega

theorem short_price {g : ℕ} (ht : rateOK j w e h n g) :
    0 < payment w ∧ (h:ℝ)*readQ g/250 ≤ shortSum (step (j+1)) (payment w) := by
  obtain ⟨hw,hu,rfl⟩ := ht
  refine ⟨by unfold payment; positivity,?_⟩
  rw [shortSum,← Finset.mul_sum,one_div,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (grouped_price j w e h n).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hu) fun i _ _ => all_pos _ _ _

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
