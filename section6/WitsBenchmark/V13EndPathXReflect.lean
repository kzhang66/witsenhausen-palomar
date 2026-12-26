/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXPower
public import WitsBenchmark.V13EndPathXKernel
public import WitsBenchmark.V13EndPathXScalar

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}


def reflect46 (a : ℕ → ℝ) (j : ℕ) := (-1:ℝ)^j*a j

theorem poly_reflect (a : ℕ → ℝ) (x : ℝ) : poly46 (reflect46 a) x = poly46 a (-x) := by
  unfold reflect46 poly46
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [←mul_assoc,←mul_pow,mul_neg_one]

theorem poly_area_reflect (a : ℕ → ℝ) :
    scalarW (poly46 (reflect46 a)) (poly46 (reflect46 a)) = scalarW (poly46 a) (poly46 a) := by
  have hh := intervalIntegral.integral_comp_sub_left (a:=(-1:ℝ)) (b:=1)
    (fun x => poly46 a x*poly46 a x) 0
  unfold scalarW
  simp only [poly_reflect]
  simpa only [zero_sub,neg_neg] using hh

theorem poly_right (a : ℕ → ℝ) (hx : |x-1| ≤ 0.00061) :
    poly46 a x^2 ≤ maxK * scalarW (poly46 a) (poly46 a) := by
  have hh := scalar_eval_bound (poly46_cont a) (kernel_cont _) pos_maxK (kernel_bound hx)
  rwa [reproduce_poly] at hh

theorem poly_left (a : ℕ → ℝ) (hx : |x+1| ≤ 0.00061) :
    poly46 a x^2 ≤ maxK * scalarW (poly46 a) (poly46 a) := by
  have hh : |-x-1| ≤ 0.00061 := by rw [show -x-1 = -(x+1) by ring,abs_neg];exact hx
  have he := poly_right (reflect46 a) hh
  rwa [poly_area_reflect,poly_reflect,neg_neg] at he

end Wits.Gaussian.V13.FixedPath
