/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureExp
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

def approxE (n u e : ℕ) := 
  (u:ℝ) ≤ Q*exp (-(n:ℝ)/2000000) ∧
  (Q:ℝ)*exp (-(n:ℝ)/2000000) ≤ u+(e:ℝ)

theorem atom_close : approxE 1 atom 1 := by
  have h := Real.exp_bound (show |(-1:ℝ)/2000000| ≤ 1 by norm_num [abs_div]) (n:=6) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial,abs_le,abs_div] at h
  norm_num [approxE,Q,atom]
  constructor <;> linarith only [h.1,h.2]

theorem times_bounds (u v : ℕ) :
    (timesQ u v:ℝ)*Q ≤ (u:ℝ)*v ∧ (u:ℝ)*v ≤ ((timesQ u v:ℝ)+1)*Q := by
  have hl : timesQ u v * Q ≤ u*v := Nat.div_mul_le_self _ _
  have hu : u*v < (timesQ u v+1)*Q := by
    rw [mul_comm _ Q]
    exact Nat.lt_mul_div_succ _ (by decide : 0<Q)
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu.le⟩

theorem approx_join {m n u v r s : ℕ} (h : approxE m u r) (h' : approxE n v s) :
    approxE (m+n) (timesQ u v) (r+s+1) := by
  have hQ : 0 < (Q:ℝ) := by norm_num [Q]
  let A := exp (-(m:ℝ)/2000000)
  let B := exp (-(n:ℝ)/2000000)
  have hp : 0 < A := Real.exp_pos _
  have hA : A ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  have hB : B ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
  have hv : (v:ℝ) ≤ Q := h'.1.trans (mul_le_of_le_one_right hQ.le hB)
  have hl := (times_bounds u v).1.trans (mul_le_mul h.1 h'.1 (Nat.cast_nonneg _) (mul_pos hQ hp).le)
  have hm := mul_le_mul_of_nonneg_right h'.2 (mul_pos hQ hp).le
  have hn := mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg (α:=ℝ) v)
  unfold approxE
  rw [Nat.cast_add,neg_add,add_div,Real.exp_add,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  change _ ≤ (Q:ℝ)*(A*B) ∧ (Q:ℝ)*(A*B) ≤ _
  constructor
  · apply le_of_mul_le_mul_right _ hQ
    linarith only [hl]
  · apply le_of_mul_le_mul_right _ hQ
    linarith only [hm,hn,(times_bounds u v).2,
      mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α:=ℝ) r),
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hQ.le hA) (Nat.cast_nonneg (α:=ℝ) s)]

theorem squared (n : ℕ) : approxE (2^n) (squareN n) (2*2^n-1) := by
  induction n with
  | zero => exact atom_close
  | succ n ih =>
    have hp : 0 < 2^n := by positivity
    have hh := approx_join ih ih
    rw [squareN,pow_succ]
    convert hh using 1 <;> omega

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
