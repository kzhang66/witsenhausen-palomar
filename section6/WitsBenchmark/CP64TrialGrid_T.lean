/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP61Endcap_T
public import WitsBenchmark.CP63Price

@[expose] public section

/-! Use the outward branch from E.16 to transport the shifted-trial
inequality to actual adjacent canonical cuts on each ray. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
set_option maxRecDepth 50000
set_option maxHeartbeats 17000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {p c : ℝ}


/-- The only posterior upper estimate needed to use the shifted trial.
The mass ratio and outgoing gap may be used in proving this estimate. -/
def ShiftedRisk :=
  ∀ T ∈ classical.canonical, ∀ p c : ℝ, p ∈ Icc (31.59:ℝ) 32.36 →
    p ∈ jumps T → c ∈ jumps T → Next T p c → c-p ∈ Ioc (5.8:ℝ) 8.06 →
    3401*Outer.Q classical c ≤ Source.mass classical p c →
    7.28 ≤ T c-Outer.intervalMean classical T p c →
      R (classical.fit T) (Outer.intervalMean classical T p c+0.15) ≤ 0.13



end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid

end
