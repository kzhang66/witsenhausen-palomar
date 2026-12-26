/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRows
public import WitsBenchmark.CP85TallyTrialBins_M
public import Wits.CentralDensity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem cubed_lower (m u : ℕ) (hm : 0 < (m:ℝ)) :
    (cubed m u:ℝ)/(6*(m:ℝ)^3) ≤ exp ((u:ℝ)/m) := by
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by positivity) 4)
  unfold cubed cubeNum cubeOdd
  norm_num [Finset.sum_range_succ,Nat.factorial]
  apply le_of_eq;field_simp [hm.ne'];ring

theorem rev_lower (m u : ℕ) (hm : 0 < (m:ℝ)) :
    (rev m u:ℝ)/(6*(m:ℝ)^3) ≤ exp (-((u:ℝ)/m)) := by
  by_cases h : cubeNum m u ≤ cubeOdd m u
  · rw [rev,Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div];exact (Real.exp_pos _).le
  apply le_trans _ (Central.cubic_floor (by positivity))
  rw [rev,Nat.cast_sub (le_of_not_ge h)]
  unfold cubeNum cubeOdd
  push_cast
  apply le_of_eq;field_simp [hm.ne'];ring

theorem over_upper (m u : ℕ) (hm : 0 < (m:ℝ)) (hu : u ≤ m) :
    exp ((u:ℝ)/m) ≤ ((2*m*cubed m u+u^4:ℕ):ℝ)/(12*(m:ℝ)^4) := by
  have h := Real.exp_bound' (x:=(u:ℝ)/m) (by positivity)
    (by rw [div_le_one hm];exact_mod_cast hu) (by decide : 0<4)
  have ht : 0 ≤ ((u:ℝ)/m)^4 := by positivity
  apply h.trans
  unfold cubed cubeNum cubeOdd
  norm_num [Finset.sum_range_succ,Nat.factorial]
  have he : ((2:ℝ)*m*(6*(m:ℝ)^3+3*m*(u:ℝ)^2+(6*(m:ℝ)^2*u+(u:ℝ)^3))+(u:ℝ)^4)/(12*(m:ℝ)^4) =
      1+(u:ℝ)/m+((u:ℝ)/m)^2/2+((u:ℝ)/m)^3/6+((u:ℝ)/m)^4/12 := by
    field_simp [hm.ne'];ring
  linarith only [he,ht]

theorem low_pow (u : ℕ) :
    (below u:ℝ) ≤ (unit:ℝ)*exp ((u:ℝ)/base) := by
  have h := pow_le_pow_left₀ (by positivity) (cubed_lower arg u (by norm_num [arg,base,mesh])) 8
  rw [div_pow,← Real.exp_nat_mul,div_le_iff₀ (by norm_num [arg,base,mesh])] at h
  rw [below,unit,Nat.cast_pow, mul_comm]
  push_cast
  norm_num [arg,base,mesh] at h ⊢
  convert h using 2; ring_nf

theorem before_pow (u : ℕ) :
    (before u:ℝ) ≤ (unit:ℝ)*exp (-((u:ℝ)/base)) := by
  have h := pow_le_pow_left₀ (by positivity) (rev_lower arg u (by norm_num [arg,base,mesh])) 8
  rw [div_pow,← Real.exp_nat_mul,div_le_iff₀ (by norm_num [arg,base,mesh])] at h
  rw [before,unit,Nat.cast_pow,mul_comm]
  push_cast
  norm_num [arg,base,mesh] at h ⊢
  convert h using 2; ring_nf

theorem high_pow (u : ℕ) (hu : u ≤ arg) :
    (overUnit:ℝ)*exp ((u:ℝ)/base) ≤ (over u:ℝ) := by
  have h := pow_le_pow_left₀ (Real.exp_pos _).le (over_upper arg u (by norm_num [arg,base,mesh]) hu) 8
  rw [div_pow,← Real.exp_nat_mul,le_div_iff₀ (by norm_num [arg,base,mesh])] at h
  rw [over,overUnit,Nat.cast_pow,mul_comm]
  push_cast at h ⊢
  norm_num [arg,base,mesh] at h ⊢
  convert h using 2; ring_nf

end Wits.Gaussian.Local.Low.GridBound
