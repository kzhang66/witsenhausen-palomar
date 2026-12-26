/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingDot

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

theorem front_eq (A B n i : ℕ) (hi : i ≤ n) :
    column A i * radix^i * B = front A B n i +
      radix^(n+1) * (column A i * (B/radix^(n-i+1))) := by
  have he : radix^(n+1) = radix^i * radix^(n-i+1) := by
    rw [← pow_add,show i+(n-i+1)=n+1 by omega]
  unfold front
  rw [he]
  conv_lhs => rhs; rw [← Nat.mod_add_div B (radix^(n-i+1))]
  ring

theorem digit_bound_sum (A B n : ℕ) (ha : clipped A 320) (hn : 319 ≤ n)
    (h₁ : ∀ i < 320, column A i < wlim)
    (h₂ : ∀ i < 320, column B (n-i) < ulim) :
    (∑ i ∈ Finset.range 320, column A i * column B (n-i)) ≤ column (A*B) n := by
  let S := ∑ i ∈ Finset.range 320,front A B n i
  let rest := ∑ i ∈ Finset.range 320,column A i * (B/radix^(n-i+1))
  have he : A*B = S + radix^(n+1)*rest := by
    calc
      _ = (∑ i ∈ Finset.range 320,column A i * radix^i)*B :=
        congrArg (fun t => t*B) (toWord ha)
      _ = _ := by
        unfold S rest
        rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi =>
          front_eq A B n i (by have := Finset.mem_range.mp hi;omega)
  have ht (i : ℕ) (hi : i ∈ Finset.range 320) :=
    front_bounds A B (show i ≤ n by have := Finset.mem_range.mp hi;omega)
      (h₁ i (Finset.mem_range.mp hi)) (h₂ i (Finset.mem_range.mp hi))
  have hs : S < radix^(n+1) := by
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i hi => (ht i hi).2) ?_
    rw [Finset.sum_const,Finset.card_range,smul_eq_mul,← mul_assoc,pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by decide +kernel : 320*(wlim*ulim) < radix)
      (pow_pos radix_pos _)
  rw [mod_digit,he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs,
    Nat.le_div_iff_mul_le (pow_pos radix_pos _),Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => (ht i hi).1

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
