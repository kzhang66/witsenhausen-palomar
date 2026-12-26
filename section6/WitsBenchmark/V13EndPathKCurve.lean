/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKConfirm
public import WitsBenchmark.V13EndPathKOutside_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


def arcSeries (r : List ℤ) (s : ℝ) :=
  (∑ k ∈ Finset.range 21, (atIndex r k:ℝ)*cheb k s)/(arcScale:ℝ)

theorem zero_value (k : ℕ) : cheb k 0 = (zeroT k:ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [cheb,zeroT]
  | one => simp [cheb,zeroT]
  | more k ih _ => rw [recur,zeroT,ih];simp

theorem series_zero (r : List ℤ) : arcSeries r 0 = (central r:ℝ)/arcScale := by
  unfold arcSeries central
  simp only [zero_value,Int.cast_sum,Int.cast_mul]

theorem real_coeff (r : List ℤ) {s : ℝ} (hs : |s| ≤ 1) :
    |arcSeries r s| ≤ (absRow r:ℝ)/arcScale := by
  rw [arcSeries,abs_div,abs_of_pos arith_scale]
  apply div_le_div_of_nonneg_right _ arith_scale.le
  rw [absRow,Nat.cast_sum]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range 21) (fun k => (atIndex r k:ℝ)*cheb k s)) ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul,Nat.cast_natAbs,Int.cast_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (cheb_bounded k hs)

theorem arc_drift (r : List ℤ) {s : ℝ} (hs : |s| ≤ 0.00000875)
    (hv : movement r*1000 ≤ 11*arcScale) :
    |arcSeries r s-arcSeries r 0| ≤ 0.00000011 := by
  have hn : (movement r:ℝ)*1000 ≤ 11*(arcScale:ℝ) := by exact_mod_cast hv
  have hp := arith_scale
  rw [arcSeries,arcSeries,←sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,←Finset.sum_sub_distrib]
  refine le_trans ?_ (show (movement r:ℝ)*|s| ≤ 0.00000011*arcScale by
    linarith only [hn,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) (movement r)),hp])
  rw [movement,Nat.cast_sum,Finset.sum_mul]
  apply le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range 21) (fun k => (atIndex r k:ℝ)*cheb k s-(atIndex r k:ℝ)*cheb k 0))
  refine Finset.sum_le_sum fun k _ => ?_
  rw [←mul_sub,abs_mul,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left (phase_move (hs.trans (by norm_num)) k) (abs_nonneg _)

end Wits.Gaussian.V13.FixedPath
