/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInBudget

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem far_power (hx : 7 ≤ x) :
    x^3 ≤ 343*exp (3*(x-7)) := by
  have h0 : x ≤ 7*exp (x-7) := by linarith only [hx,Real.add_one_le_exp (x-7)]
  have h1 := pow_le_pow_left₀ (by linarith only [hx] : 0 ≤ x) h0 3
  rw [mul_pow,← Real.exp_nat_mul] at h1
  norm_num at h1
  exact h1

theorem far_const : 40*343*(0.4:ℝ) ≤ 0.00005*exp 20 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith only [Real.exp_one_gt_d9] : 2.7 ≤ exp 1) 20
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  linarith only [h]

theorem far_pdf (hx : 7 ≤ x) (hy : x-0.6 ≤ |y|) :
    40*x^3*bell y ≤ 0.00005*exp (7-x) := by
  have h0 : 0 ≤ x := by linarith only [hx]
  have h1 := pow_le_pow_left₀ (by linarith only [hx] : 0 ≤ x-0.6) hy 2
  rw [sq_abs] at h1
  have h2 : 20+3*(x-7)+ -(y^2/2) ≤ 7-x := by
    linarith only [h1,sq_nonneg (x-7),hx]
  have he : bell y ≤ 0.4*exp (-(y^2/2)) := by
    rw [bell_eq,Quad.shape]
    exact mul_le_mul_of_nonneg_right (by linarith only [factor_both.2]) (Real.exp_pos _).le
  calc
    40*x^3*bell y ≤ 40*(343*exp (3*(x-7)))*(0.4*exp (-(y^2/2))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (far_power hx) (by norm_num)) he
        (gaussianPDFReal_nonneg ..) (by positivity)
    _ = 40*343*0.4*exp (3*(x-7))*exp (-(y^2/2)) := by ring
    _ ≤ 0.00005*exp 20*exp (3*(x-7))*exp (-(y^2/2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right far_const (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ ≤ 0.00005*exp (7-x) := by
      rw [mul_assoc 0.00005,← Real.exp_add,mul_assoc,← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) (by norm_num)

theorem far_basic (hz : 7 ≤ |z|) (hv : |v| ≤ 2*|z|+18) (ht : |t| ≤ 0.6) :
    -(20*|z|^3*bell (z-t)) ≤ basic t z v := by
  have hs : |z|-0.6 ≤ |z-t| := by
    have he := abs_add_le (z-t) t
    rw [sub_add_cancel] at he
    linarith only [he,ht]
  have hp : |z-t| ≤ 2*|z| := by linarith only [abs_sub z t,ht,hz]
  have h0 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (by linarith only [hs,hz] : 1 ≤ |z-t|) 2
  rw [sq_abs] at h0
  have hn : 0 ≤ h2 (z-t) := by unfold h2;linarith only [h0]
  have hq : |h2 (z-t)| ≤ (2*|z|)^2 := by
    rw [abs_of_nonneg hn]
    have he := box_pow hp 2
    exact (sub_le_self _ zero_le_one).trans ((le_abs_self _).trans he)
  have he : |2*(z-t)+t*h2 (z-t)| ≤ 4*|z|^2 := by
    have hx := triangle_sum (box_mul (box_pos (by norm_num : (0:ℝ) ≤ 2)) hp) (box_mul ht hq)
    linarith only [hx,hz,mul_nonneg (sub_nonneg.mpr hz) (abs_nonneg z)]
  have hh := box_mul he (show |v| ≤ 5*|z| by linarith only [hv,hz])
  have hw : -(20*|z|^3) ≤ h2 (z-t)/2*v^2-(2*(z-t)+t*h2 (z-t))*v := by
    linarith only [(le_abs_self _).trans hh,mul_nonneg (div_nonneg hn (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg v)]
  unfold basic
  linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ bell (z-t) from gaussianPDFReal_nonneg ..)]

end Wits.Gaussian.Local.Low.Incoming
