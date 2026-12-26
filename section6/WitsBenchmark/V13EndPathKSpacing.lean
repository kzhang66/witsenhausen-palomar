/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKReference
public import WitsBenchmark.V13EndJointSquares_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


def radN (i j : Fin 13) := (centerN j-centerN i)+(centerN i-centerN j)
def shiftN : ℕ := 720000800000000000000
def distN (i j : Fin 13) := min (14*arcScale) (radN i j-shiftN)

theorem arith_scale : 0 < (arcScale:ℝ) := by norm_num [arcScale]
theorem center_order_check : ∀ i j : Fin 13, i < j → centerN i < centerN j := by decide +kernel
theorem distance_check : ∀ i j : Fin 13, j ≠ i →
    shiftN ≤ radN i j ∧ 55*arcScale < 10*distN i j := by decide +kernel

theorem center_sorted : StrictMono centerRef := by
  intro i j hij
  exact sub_lt_sub_right (div_lt_div_of_pos_right
    (Nat.cast_lt.mpr (center_order_check i j hij)) arith_scale) _

theorem cast_distance (i j : Fin 13) (hij : j ≠ i) :
    separation centerRef i j = (distN i j:ℝ)/arcScale := by
  have hp := arith_scale
  have hh : (radN i j:ℝ) = |(centerN j:ℝ)-centerN i| := by
    unfold radN
    rcases le_total (centerN i) (centerN j) with hi|hi
    · rw [Nat.sub_eq_zero_of_le hi,add_zero,Nat.cast_sub hi,abs_of_nonneg
        (sub_nonneg.mpr (Nat.cast_le.mpr hi))]
    · rw [Nat.sub_eq_zero_of_le hi,zero_add,Nat.cast_sub hi,abs_of_nonpos
        (sub_nonpos.mpr (Nat.cast_le.mpr hi)),neg_sub]
  have he : (shiftN:ℝ)/arcScale = 0.900001 := by norm_num [shiftN,arcScale]
  rw [separation,centerRef,centerRef,sub_sub_sub_cancel_right,←sub_div,abs_div,abs_of_pos hp,
      distN,Nat.cast_min,Nat.cast_sub (distance_check i j hij).1,Nat.cast_mul,Nat.cast_ofNat,
      ←min_div_div_right hp.le,mul_div_cancel_right₀ _ hp.ne',sub_div,hh,he]

theorem separated (i j : Fin 13) (hij : j ≠ i) : 5.5 < separation centerRef i j := by
  have he : 55*(arcScale:ℝ) < 10*(distN i j:ℝ) := by exact_mod_cast (distance_check i j hij).2
  rw [cast_distance i j hij,lt_div_iff₀ arith_scale]
  linarith

end Wits.Gaussian.V13.FixedPath
