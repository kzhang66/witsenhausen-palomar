/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP97Local
public import WitsBenchmark.Main79Location

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
open Geo.OuterTrial.FineGate.Force.Curved.Screen
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option Elab.async false

theorem local_start_all :
    ∀ T ∈ classical.canonical, LocalStart T (R (classical.fit T)) :=
  Inward.Jumps.start_numeric canonical_location


end Wits.Gaussian.V14.Staircase.Central77
