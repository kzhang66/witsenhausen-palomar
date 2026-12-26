/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracDiscount
public import WitsBenchmark.PracTrapezoid
public import WitsBenchmark.PracRestricted

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

theorem limit_pos (ha : 0 < a) (b t : ℝ) : 0 < limit a b t :=
  lt_of_lt_of_le (div_pos (by norm_num) ha) (le_max_left _ _)

theorem limit_cell (ha : 0 < a) (hab : a ≤ b) (ht : t ∈ Icc l r) :
    limit a b t ≤ max (3/a) (b*(max r (1-l))^2-3/b) := by
  have hh : 0 ≤ max t (1-t) := by
    rcases le_total 0 t with h|h
    · exact h.trans (le_max_left _ _)
    exact le_max_of_le_right (by linarith)
  have he : max t (1-t) ≤ max r (1-l) := max_le_max ht.2 (sub_le_sub_left ht.1 _)
  exact max_le_max le_rfl (sub_le_sub_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hh he 2) (ha.le.trans hab)) _)

theorem rebate_pos (hd : 0 ≤ d) (hd' : d ≤ 10) : 0 ≤ rebate d := by
  rw [rebate];linarith only [pow_le_pow_left₀ hd hd' 2]

structure Leg (a b g m n l r : ℝ) where
  x : ℝ
  y : ℝ
  D : ℝ
  posx : 0 < x
  posy : 0 < y
  left : ∀ t ∈ Icc l r, x ≤ m*ladder (g*t)
  right : ∀ t ∈ Icc l r, y ≤ n*weight false (g*(1-t))
  bound : ∀ t ∈ Icc l r, limit a b t ≤ D
  valid : 0 ≤ rebate D

def Leg.value (F : Leg a b g m n l r) (z : ℝ) := rebate F.D*ordinate z F.x F.y l r
def Leg.integrand (F : Leg a b g m n l r) (z t : ℝ) := rebate F.D*core z t F.x F.y

theorem Leg.safe (F : Leg a b g m n l r) (ha : 0 < a) (hz : 0 ≤ z)
    (ht : t ∈ Icc l r) :
    F.integrand z t ≤ rebate (limit a b t)*core z t (m*ladder (g*t)) (n*weight false (g*(1-t))) := by
  have h1 := (F.valid.trans (rebate_decreases (limit_pos ha b t).le (F.bound t ht)))
  exact mul_le_mul (rebate_decreases (limit_pos ha b t).le (F.bound t ht))
    (core_weaken hz F.posx.le F.posy.le (F.left t ht) (F.right t ht) t)
    (core_nonneg hz F.posx.le F.posy.le t) h1

theorem Leg.under (F : Leg a b g m n l r) (hl : l < r) (hz : 0 ≤ z) :
    F.value z ≤ ∫ t in l..r, F.integrand z t := by
  unfold Leg.value Leg.integrand
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (trapezoid F.posx F.posy hz hl) F.valid

theorem Leg.cont (F : Leg a b g m n l r) (z : ℝ) : Continuous (F.integrand z) :=
  continuous_const.mul (continuous_core F.posx F.posy z)

end Wits.Gaussian.Local.Charge
