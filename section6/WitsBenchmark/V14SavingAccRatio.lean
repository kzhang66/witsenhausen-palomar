/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCharge
public import WitsBenchmark.V14SavingTrialLower
public import WitsBenchmark.V14SavingWitness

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

theorem positive_bound {n : ℕ} (h : n ≤ 10000000) :
    exp ((n:ℝ)/2000000) ≤ readQ (positiveExp n) := by
  unfold positiveExp
  split
  next =>
    have hn : (n:ℝ) ≤ 10000000 := by exact_mod_cast h
    apply le_trans (Real.exp_le_exp.mpr (by linarith : (n:ℝ)/2000000 ≤ 5))
    have hh : exp 5 = exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hh]
    have ht : exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
    apply le_trans (pow_le_pow_left₀ (Real.exp_pos _).le ht 5)
    norm_num [readQ,Q]
  next he =>
    have hh : 0 < readQ (loE n) := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)) qpos
    have hf := (exp_bounds n).1
    rw [neg_div,Real.exp_neg] at hf
    apply le_trans _ (floor_up _ _ (Nat.pos_of_ne_zero he))
    have hf' := inv_anti₀ hh hf
    rw [inv_inv] at hf'
    push_cast
    refine hf'.trans (le_of_eq ?_)
    have hq := qpos
    unfold readQ
    field_simp

theorem ratio_bound (j i : ℕ) (hj : j ≤ 40) (hi : i < 2000) :
    ratio ((j:ℝ)/40) (node (i+1)) ≤ readQ (ratioHi j i) := by
  let a := 250*j*i
  let b := 250*j*999 + 625*j*j
  have he : (j:ℝ)/40*node (i+1)-((j:ℝ)/40)^2/2 = ((a:ℝ)-b)/2000000 := by
    unfold node a b
    push_cast
    ring
  unfold ratio
  rw [he]
  by_cases hh : a ≤ b
  · change _ ≤ readQ (if a ≤ b then hiE (b-a) else positiveExp (a-b))
    rw [if_pos hh]
    convert (exp_bounds (b-a)).2 using 2
    rw [Nat.cast_sub hh]
    ring
  change _ ≤ readQ (if a ≤ b then hiE (b-a) else positiveExp (a-b))
  rw [if_neg hh,← Nat.cast_sub (Nat.le_of_not_le hh)]
  apply positive_bound
  have h₁ : 250*j ≤ 10000 := by omega
  have h₂ : a ≤ 10000*i := Nat.mul_le_mul_right _ h₁
  unfold b
  have h₃ : a-250*j*999 = 250*j*(i-999) := (Nat.mul_sub _ _ _).symm
  have h₄ := Nat.mul_le_mul_right (i-999) h₁
  omega

theorem node_major (i : ℕ) (hz : z ∈ Ioc (node i) (node (i+1))) :
    φ 0 z ≤ readQ (bellNode i) := by
  apply upperBell
  unfold node at hz
  push_cast at hz
  rw [Nat.cast_max, trunc, trunc]
  push_cast
  rcases max_choice ((999:ℝ)-i) 0 with h|h <;>
    rcases max_choice ((i:ℝ)-1000) 0 with g|g <;>
    rw [h,g,div_le_iff₀ (by norm_num : (0:ℝ)<200),max_le_iff] <;>
    constructor <;> linarith [hz.1,hz.2,le_abs_self z,neg_le_abs z]

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
