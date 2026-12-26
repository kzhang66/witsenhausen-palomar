/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureDot_M
public import WitsBenchmark.V14SavingRows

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

variable {i n W : ℕ}

theorem radix_pos : 0 < radix := by decide +kernel

theorem qshift (u i : ℕ) : u >>> (width*i) = u / radix^i := by
  rw [Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem dec (u i : ℕ) : column u i = u / radix^i % radix := by rw [column,qshift]

theorem mod_digit (u i : ℕ) : column u i = u % radix^(i+1) / radix^i := by
  rw [dec,pow_succ,Nat.mod_mul_right_div_self]

theorem prefix_digit (u n : ℕ) :
    (∑ i ∈ Finset.range n, column u i*radix^i) = u % radix^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,mod_digit]
    have h := Nat.mod_add_div (u%radix^(n+1)) (radix^n)
    rw [Nat.mod_mod_of_dvd u (pow_dvd_pow radix (by omega : n ≤ n+1))] at h
    rw [mul_comm (u % radix^(n+1) / radix^n)]
    exact h

theorem toWord {u N : ℕ} (h : clipped u N) :
    u = ∑ i ∈ Finset.range N,column u i*radix^i := by
  unfold clipped at h
  rw [qshift] at h
  have he := Nat.mod_add_div u (radix^N)
  rw [h,mul_zero,add_zero] at he
  rw [prefix_digit,he]

def front (A B n i : ℕ) := column A i * radix^i * (B % radix^(n-i+1))

theorem front_bounds (A B : ℕ) (h : i ≤ n) (ha : column A i < wlim) (hb : column B (n-i) < ulim) :
    column A i*column B (n-i)*radix^n ≤ front A B n i ∧
    front A B n i ≤ wlim*ulim*radix^n := by
  have hl : column B (n-i)*radix^(n-i) ≤ B%radix^(n-i+1) := by
    rw [mod_digit];exact Nat.div_mul_le_self _ _
  have hu : B%radix^(n-i+1) ≤ ulim*radix^(n-i) := by
    rw [mod_digit] at hb
    exact ((Nat.div_lt_iff_lt_mul (pow_pos radix_pos _)).mp hb).le
  have he : radix^i*radix^(n-i) = radix^n := by rw [← pow_add,Nat.add_sub_of_le h]
  unfold front
  constructor
  · refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left _ hl)
    rw [← he]
    ring
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ ha.le) hu).trans (le_of_eq ?_)
  rw [← he]
  ring

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
