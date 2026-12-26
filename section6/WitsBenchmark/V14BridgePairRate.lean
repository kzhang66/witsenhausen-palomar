/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixQuadratic_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {r z : ℝ}
def credit (r : ℝ) := 1 - 80*r^2

theorem credit_pos (hr : |r| ≤ 0.005) : 0 < credit r := by
  unfold credit
  nlinarith only [sq_le_sq' (abs_le.mp hr).1 (abs_le.mp hr).2]

theorem exp_upper (hz : |z| ≤ 0.06) :
    Real.exp z ≤ 1+z+0.55*z^2 := by
  have he := (abs_le.mp (Real.exp_bound (hz.trans (by norm_num)) (by decide : 0<3))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  have hp : |z|^3 ≤ 0.06*z^2 := by
    rw [pow_succ,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)
  linarith only [he,hp,sq_nonneg z]

theorem paired_exp (hr : |r| ≤ 0.005) (hz : |z| ≤ 12) :
    credit r * (Real.exp (r^2/2+z*r) + Real.exp (r^2/2-z*r)) ≤ 2 := by
  have h : |z*r| ≤ 0.06 := by
    rw [abs_mul]
    exact (mul_le_mul hz hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h₁ := exp_upper h
  have h₂ := exp_upper (show |-(z*r)| ≤ 0.06 by rwa [abs_neg])
  have hh : (z*r)^2 ≤ 144*r^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2).trans
      (by norm_num)) (sq_nonneg _)
  have hc := credit_pos hr
  have hb : credit r * (Real.exp (z*r)+Real.exp (-(z*r))) ≤ 2 * Real.exp (-(r^2/2)) := by
    have hu : Real.exp (z*r)+Real.exp (-(z*r)) ≤ 2+158.4*r^2 := by
      linarith only [h₁,h₂,hh]
    apply (mul_le_mul_of_nonneg_left hu hc.le).trans
    unfold credit
    linarith only [Real.add_one_le_exp (-(r^2/2)),sq_nonneg r,sq_nonneg (r^2)]
  rw [sub_eq_add_neg, Real.exp_add,Real.exp_add,←mul_add,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans
  rw [mul_left_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
end Wits.Gaussian.V14.RayProof.Midpoint
