/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Main103Unified_T
public import WitsBenchmark.Main95Slope_T
public import WitsBenchmark.Main106Sweep_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Outer.Ranking
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 41000
set_option Elab.async false

theorem later132 : ∀ V ∈ classical.canonical, LaterOnly classical V :=
  slopes95 all_passages103

theorem covered132 : Actual (fun y => ∃ d : Mark, d.tracks y ∧ reduced106 d) :=
  covered106 all_passages103 later132



end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
set_option pp.fullNames true
