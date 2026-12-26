/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAAFourier

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Wits.Gaussian.V13.Discrete
variable {F : ℂ → ℂ} {A B D M W : ℝ}

def geometric135 (b k : ℤ) := (0.92:ℝ)^(k+b).natAbs
def lattice135 (k : ℤ) := geometric135 (-8100) k+geometric135 8100 k

theorem geometric135_sum (b : ℤ) : HasSum (geometric135 b) 24 := by
  have hh := geometric_pair 1 0.92 (by norm_num) (by norm_num)
  have h := (Equiv.addRight b).hasSum_iff.mpr hh
  norm_num [Function.comp_def,Equiv.coe_addRight] at h
  unfold geometric135
  norm_num
  exact h

theorem lattice135_sum : HasSum lattice135 48 := by
  simpa only [show (24:ℝ)+24=48 by norm_num] using! (geometric135_sum (-8100)).add (geometric135_sum 8100)

theorem geometric135_nonneg (b k : ℤ) : 0 ≤ geometric135 b k := by
  unfold geometric135;positivity

theorem lattice_nonneg (k : ℤ) : 0 ≤ lattice135 k :=
  add_nonneg (geometric135_nonneg _ _) (geometric135_nonneg _ _)

theorem base135 : Real.exp (-(12/135)) ≤ 0.92 := by
  rw [Real.exp_neg]
  exact (inv_anti₀ (by norm_num) (Real.add_one_le_exp (12/135))).trans (by norm_num)

end Wits.Gaussian.V13.FixedPath
