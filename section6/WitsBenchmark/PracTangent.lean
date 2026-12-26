/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracJoinedSum

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

def price (a w t : ℝ) :=
  0.08*t-0.04-(0.04-0.038425-0.003*w)*t^2-0.000004*a^2*t^4
def rate (w : ℝ) := 0.001575-0.003*w
def intercept (a w y : ℝ) := rate w*y^2+0.000012*a^2*y^4
def slope (a w y : ℝ) := 0.08-2*rate w*y-0.000016*a^2*y^3

theorem tangent (hw : w ≤ 0.16) (h0 : 0 ≤ a) (ha : a ≤ d) (y t : ℝ) :
    price d w t ≤ intercept a w y-0.04+slope a w y*t := by
  have hr : 0 ≤ rate w := by unfold rate;linarith
  have hv : 0 ≤ (t-y)^2*((t+y)^2+2*y^2) := by positivity
  unfold price intercept slope
  unfold rate at *
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 ha 2)
    (show 0 ≤ t^4 by positivity),mul_nonneg hr (sq_nonneg (t-y)),mul_nonneg (sq_nonneg a) hv]

theorem endpoints (hl : l ≤ w) (hu : w ≤ u)
    (h1 : price d l t ≤ c + q*l) (h2 : price d u t ≤ c + q*u) :
    price d w t ≤ c+q*w := by
  rcases le_total q (0.003*t^2) with h|h
  · unfold price at *
    linarith only [h2,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hu)]
  unfold price at *
  linarith only [h1,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hl)]

def factor : ℕ := 1000000
def cost (w : ℕ) := 15750-3*w
def positive (a w y : ℕ) :=
  800000*mesh^2*factor^3-(2*cost w*mesh^2*y*factor^2+160*a^2*y^3)
def initial (a w y : ℕ) :=
  cost w*mesh^2*y^2*factor^2+120*a^2*y^4

def tangentCheck (a q m w y z : ℕ) :=
  (positive a w y = 0 ∨ 345*mesh*factor ≤ 100*a*z) ∧
  initial a w y+positive a w y*z+m*mesh^2*factor^4 ≤
    (10398600+10*q*w)*mesh^2*factor^4

instance (a q m w y z : ℕ) : Decidable (tangentCheck a q m w y z) := by
  unfold tangentCheck;infer_instance

def denR : ℝ := 10000000*(mesh:ℝ)^2*factor^4
theorem denR_pos : 0 < denR := by norm_num [denR,factor,mesh]

theorem price_cast {w : ℕ} (hw : w ≤ 1600) :
    (cost w:ℝ) = 10000000*rate (w/10000) := by
  rw [cost,Nat.cast_sub (by omega)]
  push_cast
  unfold rate
  ring

theorem intercept_cast (a w y : ℕ) (hw : w ≤ 1600) :
    (initial a w y:ℝ) = denR*intercept (a/mesh) (w/10000) (y/factor) := by
  unfold initial
  push_cast
  rw [price_cast hw,intercept,denR]
  norm_num [mesh,factor]
  ring

theorem slope_cast (a w y : ℕ) (hw : w ≤ 1600) :
    denR*slope (a/mesh) (w/10000) (y/factor) ≤ (positive a w y:ℝ)*factor := by
  have h := mul_le_mul_of_nonneg_right
    (trim_up (800000*mesh^2*factor^3) (2*cost w*mesh^2*y*factor^2+160*a^2*y^3))
    (Nat.cast_nonneg (α:=ℝ) factor)
  apply le_trans _ h
  push_cast
  rw [price_cast hw,slope,denR]
  norm_num [mesh,factor]
  exact le_of_eq (by ring)

end Wits.Gaussian.Local.Low.GridBound
