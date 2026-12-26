/- Part of the Lean 4.36 version of the v14 development. -/
module
public import Wits.ClipError
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Wits.V11SwapAverage

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Text
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

variable {ι : Type} [Fintype ι] {i : ℝ → ι}

def rho (m v : ι → ℝ) (j : ℕ) (y : ℝ) :=
  ∑ k, m k * v k ^ j * gaussianPDFReal (v k) 1 y

def rate (m v : ι → ℝ) (y : ℝ) :=
  rho m v 2 y - rho m v 1 y ^ 2 / rho m v 0 y





end Wits.Gaussian.V13.Text
