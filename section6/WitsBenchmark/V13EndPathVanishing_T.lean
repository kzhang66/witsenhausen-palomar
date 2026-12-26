/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathReciprocal

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem var_growth (h : Data μ U V M) (a : ℝ) : Growth (variance μ U V a) :=
  (noise_growth h a 2 0).sub (noise_growth h a 1 0).sq

theorem r_growth (h : Data μ U V M) (a u v : ℝ) : Growth (r μ U V a u v) := by
  have he : r μ U V a u v = fun y => μm μ U V a 1 0 y-(y-u)-(y-v) := by
    funext y
    rw [noise_eq h,r]
  rw [he]
  exact ((noise_growth h a 1 0).sub (Growth.id.sub (Growth.con u))).sub
    (Growth.id.sub (Growth.con v))




end Wits.Gaussian.V13.FixedPath
