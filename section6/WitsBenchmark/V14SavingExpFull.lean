/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingExpEstimate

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

theorem digit_bound (j i : ℕ) (hj : j < 4) (hi : i < 256) :
    approxE (i*(2^(8*j))) (slot j i) (2*i*(2^(8*j))) := by
  induction i with
  | zero => simp [init_digit j hj,approxE]
  | succ i ih =>
    have hh := approx_join (ih (by omega)) (squared (8*j))
    rw [digit_step j i hj hi,Nat.succ_mul,mul_add,mul_one,add_mul]
    have hh' : 0 < 2^(8*j) := by positivity
    convert hh using 1
    omega

theorem partial_bound {n : ℕ} (h : n < 4294967296) :
    approxE n (partialE n) (2*n+3) := by
  have ha := digit_bound 0 (n%256) (by decide) (by omega)
  have hb := digit_bound 1 (n/256%256) (by decide) (by omega)
  have hc := digit_bound 2 (n/65536%256) (by decide) (by omega)
  have hd := digit_bound 3 (n/16777216) (by decide) (by omega)
  have hh := approx_join (approx_join ha hb) (approx_join hc hd)
  norm_num at hh
  unfold partialE
  convert hh using 1 <;> omega

def readQ (u : ℕ) := (u:ℝ)/Q
theorem qpos : 0 < (Q:ℝ) := by norm_num [Q]
theorem exp_bounds (n : ℕ) :
    readQ (loE n) ≤ exp (-(n:ℝ)/2000000) ∧ exp (-(n:ℝ)/2000000) ≤ readQ (hiE n) := by
  unfold loE hiE readQ
  split
  next h =>
    have hh := partial_bound h
    have hl : (((2*n+3):ℕ):ℝ) ≤ error := by
      exact_mod_cast (show 2*n+3 ≤ error by unfold error;omega)
    rw [div_le_iff₀ qpos,le_div_iff₀ qpos,Nat.cast_add,mul_comm _ (Q:ℝ)]
    exact ⟨hh.1,hh.2.trans (add_le_add_right hl _)⟩
  next =>
    rw [Nat.cast_zero,zero_div,div_self qpos.ne']
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))⟩

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
