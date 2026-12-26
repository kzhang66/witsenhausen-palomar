/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXReproduce

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}


def poly46 (a : ℕ → ℝ) (x : ℝ) := ∑ k ∈ Finset.range 46, x^k*a k

theorem power_basis (n : ℕ) : (fun x : ℝ => x^n) =
    seriesW shifted (fun j => (n.choose j:ℝ)*(-2:ℝ)^j) (n+1) := by
  funext x
  calc
    x^n = (coordT x * (-2) + 1)^n := by
      rw [show coordT x * (-2) + 1 = x by unfold coordT;ring]
    _ = _ := by
      rw [add_pow];unfold seriesW shifted
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow,mul_pow]
      ring

theorem reproduce_power (hk : k < 46) (x : ℝ) :
    scalarW (kernel46 x) (fun y => y^k) = x^k := by
  change scalarW (kernel46 x) (fun y => y^k) = (fun y : ℝ => y^k) x
  rw [power_basis,series_scalar continuous_shifted (kernel_cont x)]
  unfold seriesW
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  rw [reproduce_shifted (by omega : j<46)]

theorem poly46_cont (a : ℕ → ℝ) : Continuous (poly46 a) := by
  unfold poly46;fun_prop

theorem reproduce_poly (a : ℕ → ℝ) (x : ℝ) :
    scalarW (kernel46 x) (poly46 a) = poly46 a x := by
  have he : poly46 a = seriesW (fun j y => y^j) a 46 := by
    funext y;unfold poly46 seriesW
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [he,series_scalar (fun j => by fun_prop) (kernel_cont _)]
  unfold seriesW
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [reproduce_power (Finset.mem_range.mp hj)]

end Wits.Gaussian.V13.FixedPath
