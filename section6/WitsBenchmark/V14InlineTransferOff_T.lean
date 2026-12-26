/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14InlineTransferCutSpeed_M
public import WitsBenchmark.V14InlineTransferRayMass
public import WitsBenchmark.V14OuterE22Interior

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Reference Outer Outer.Debit Outer.Rows.Thirteen Outer.Local13
namespace Transport
variable {c : Fin 14 → ℝ} {θ : ℝ} {T h : ℝ → ℝ}

def W (θ : ℝ) (c : Fin 14 → ℝ) (T : ℝ → ℝ) :=
  Outer.Debit.norm classical 49.4 (anchorSignal θ c) T

theorem signal_lp (ha : Admissible classical.source T h) : MemLp T 2 classical.source :=
  (memLp_two_iff_integrable_sq ha.sig.aestronglyMeasurable).mpr (V11.signal_sq ha).2

theorem continued_lp (θ : ℝ) (c : Fin 14 → ℝ) : MemLp (continued θ c) 2 classical.source :=
  (anchor_lp classical θ c).sub (correction_lp _ θ c)



end Transport
end Wits.Gaussian.V14.InlineTransfer
