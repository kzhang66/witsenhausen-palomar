/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingExpFull
public import WitsBenchmark.V14SavingPureCheckTerm
public import WitsBenchmark.V14TrialSeries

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

theorem qnn (m : ℕ) : 0 ≤ readQ m := div_nonneg (Nat.cast_nonneg _) qpos.le

theorem read_add (m n : ℕ) : readQ (m+n) = readQ m + readQ n := by
  unfold readQ
  rw [Nat.cast_add,add_div]

theorem read_sub (m n : ℕ) : readQ (m-n) = max (readQ m - readQ n) 0 := by
  rcases le_total n m with h|h
  · unfold readQ
    rw [Nat.cast_sub h,sub_div,max_eq_left]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h) qpos.le)
  · rw [Nat.sub_eq_zero_of_le h,max_eq_right]
    · simp [readQ]
    exact sub_nonpos.mpr (div_le_div_of_nonneg_right (by exact_mod_cast h) qpos.le)

theorem floor_down (u v : ℕ) (hv : 0 < v) :
    readQ (u/v) ≤ (u:ℝ)/v/Q := by
  apply div_le_div_of_nonneg_right _ qpos.le
  rw [le_div_iff₀ (Nat.cast_pos.mpr hv)]
  exact_mod_cast Nat.div_mul_le_self u v

theorem floor_up (u v : ℕ) (hv : 0 < v) :
    (u:ℝ)/v/Q ≤ readQ (u/v+1) := by
  apply div_le_div_of_nonneg_right _ qpos.le
  rw [div_le_iff₀ (Nat.cast_pos.mpr hv),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ u hv).le

theorem lowFactor : (normLo:ℝ)/10000000000000000000 ≤ unitFactor := by
  have h := Trial.normalizer.1
  norm_num [Trial.lowC, Trial.prec] at h
  norm_num [normLo]
  linarith only [h]

theorem highFactor : unitFactor ≤ (normHi:ℝ)/10000000000000000000 := by
  have h := Trial.normalizer.2
  norm_num [Trial.highC, Trial.prec] at h
  norm_num [normHi]
  linarith only [h]

theorem lowerBell (i : ℕ) (h : |x| ≤ (i:ℝ)/200) :
    readQ (bellLo i) ≤ φ 0 x := by
  have hh : readQ (loE (25*i*i)) ≤ exp (-(0-x)^2/2) := by
    refine (exp_bounds _).1.trans (Real.exp_le_exp.mpr ?_)
    push_cast
    nlinarith only [sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2]
  rw [φ,normalize,W]
  refine (floor_down _ _ (by decide : 0<10000000000000000000)).trans ?_
  push_cast
  convert mul_le_mul lowFactor hh (qnn _) norm_pos.le using 1
  unfold readQ
  ring

theorem upperBell (i : ℕ) (h : (i:ℝ)/200 ≤ |x|) :
    φ 0 x ≤ readQ (bellHi i) := by
  have hh : exp (-(0-x)^2/2) ≤ readQ (hiE (25*i*i)) := by
    refine (Real.exp_le_exp.mpr ?_).trans (exp_bounds _).2
    push_cast
    nlinarith only [sq_abs x,pow_le_pow_left₀ (by positivity) h 2]
  rw [φ,normalize,W]
  unfold bellHi
  refine (mul_le_mul highFactor hh (Real.exp_pos _).le (by positivity)).trans ?_
  apply le_trans _ (floor_up _ _ (by decide : 0<10000000000000000000))
  push_cast
  unfold readQ
  exact le_of_eq (by ring)

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
