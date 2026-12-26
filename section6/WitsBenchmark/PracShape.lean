/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracDet_M
public import WitsBenchmark.PracRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

theorem trend_pos (x : ℝ) : 0 < exp x+trend x := by
  unfold trend
  by_cases h : x ≤ 0
  · linarith [Real.exp_pos x]
  linarith [Real.add_one_le_exp x]

theorem major_exp (x : ℝ) :
    (trend x+0.62)^2 ≤ upperPoly x*(exp x+trend x) := by
  rcases le_total x 5 with h|h
  · have hh := det_nn h
    unfold detP at hh
    apply le_of_mul_le_mul_right _ (den_pos x)
    linarith only [hh,mul_le_mul_of_nonneg_left (pade_bound x) (upper_pos x).le]
  linarith only [far_nn h,mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (upper_pos x).le]

def lambda (d : ℝ) := 0.8+0.62*d^2/2
def margin (d z : ℝ) := upperPoly (d*z-d^2/2)

theorem stationary_square (d z v : ℝ) :
    d^2*(trend (d*z-d^2/2)+2*0.62-margin d z) ≤
    (d-v)^2*likelihood d z + lambda d *v^2 - 0.62*d*(z*v^2-2*v) := by
  let x := d*z-d^2/2
  let H := exp x+trend x
  have hp : 0 < H := trend_pos x
  have he : lambda d-0.62*d*z=trend x := by unfold lambda trend x;ring
  have heq : (d-v)^2*likelihood d z + lambda d*v^2 - 0.62*d*(z*v^2-2*v) =
      H*(d-v)^2-2*d*(trend x+0.62)*(d-v)+d^2*(trend x+2*0.62) := by
    rw [show likelihood d z = exp x from rfl]
    unfold H
    linarith only [congrArg (fun k => k*v^2) he]
  rw [heq]
  apply le_of_mul_le_mul_right _ hp
  have hh : (trend x+0.62)^2 ≤ margin d z*H := major_exp x
  change d^2*(trend x+2*0.62-margin d z)*H ≤ _
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg d),
    sq_nonneg (H*(d-v)-d*(trend x+0.62))]

end Wits.Gaussian.Local.Low
