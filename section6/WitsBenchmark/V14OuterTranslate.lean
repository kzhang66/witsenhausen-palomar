/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterAreaBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows

def factor (v d : ℝ) := Real.exp (-(2*v*d+d^2)/50)
def balance (u v : ℝ) := scaled v - scaled u

theorem shape_move (x d : ℝ) : sourceShape (x+d) = factor x d * sourceShape x := by
  unfold sourceShape factor
  rw [←Real.exp_add]
  congr 1
  ring

theorem factor_anti {u v d : ℝ} (hd : 0 ≤ d) (hu : u ≤ v) : factor v d ≤ factor u d := by
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hu hd]

theorem shape_interval (u v : ℝ) :
    balance u v = (unitsH:ℝ) * ∫ x in u..v, sourceShape x := by
  have hi (a b : ℝ) : IntervalIntegrable sourceShape volume a b :=
    Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _
  unfold balance scaled Harea
  rw [←intervalIntegral.integral_add_adjacent_intervals (hi 0 u) (hi u v)]
  ring

theorem left_move {u v d : ℝ} (hd : 0 ≤ d) (hu : u ≤ v) :
    factor v d * balance u v ≤ balance (u+d) (v+d) := by
  rw [shape_interval,shape_interval,mul_left_comm,←intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_comp_add_right]
  apply mul_le_mul_of_nonneg_left _ units_positive.le
  apply intervalIntegral.integral_mono_on hu
    (Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _)
  intro x hx
  rw [shape_move]
  exact mul_le_mul_of_nonneg_right (factor_anti hd hx.2) (Real.exp_pos _).le

theorem right_move {v w d : ℝ} (hd : 0 ≤ d) (hw : v ≤ w) :
    balance (v+d) (w+d) ≤ factor v d * balance v w := by
  rw [shape_interval,shape_interval,mul_left_comm (factor v d),
    ←intervalIntegral.integral_comp_add_right]
  conv_rhs => rw [←intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ units_positive.le
  apply intervalIntegral.integral_mono_on hw
    (Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _)
    (Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _)
  intro x hx
  rw [shape_move]
  exact mul_le_mul_of_nonneg_right (factor_anti hd hx.1) (Real.exp_pos _).le

theorem mass_shift {u v w a b c : ℝ} {R : ℕ} (hu : u ≤ v) (hw : v ≤ w)
    (ha : v-u ≤ b-a) (hb : v ≤ b) (hc : c-b ≤ w-v)
    (ht : balance a b ≤ (R:ℝ) * balance b c) :
    balance u v ≤ (R:ℝ) * balance v w := by
  have hd := sub_nonneg.mpr hb
  have hl := left_move hd hu
  have hr := right_move hd hw
  rw [add_sub_cancel] at hl hr
  have hi : factor v (b-v)*balance u v ≤ balance a b :=
    hl.trans (sub_le_sub_left (scaled_mono (by linarith)) _)
  have hj : balance b c ≤ factor v (b-v) * balance v w :=
    (sub_le_sub (scaled_mono (show c ≤ w+(b-v) by linarith)) le_rfl).trans hr
  apply (mul_le_mul_iff_of_pos_left (show 0 < factor v (b-v) from Real.exp_pos _)).mp
  rw [mul_left_comm]
  exact hi.trans (ht.trans (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)))

theorem balance_reflect (u v : ℝ) : balance (-v) (-u) = balance u v := by
  unfold balance scaled
  rw [area_reflect,area_reflect]
  ring

end Rows

end Wits.Gaussian.V14.Outer
