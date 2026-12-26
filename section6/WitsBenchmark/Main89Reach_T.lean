/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Main85Start_T
public import WitsBenchmark.V14NewRapidRowsLowerCarry70_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate Saving.Near
open Geo.OuterTrial.FineGate.Force.Curved.Screen
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
set_option autoImplicit false
set_option Elab.async false
variable {S T h : ℝ → ℝ}

theorem no_exception (ht : T ∈ classical.canonical) (r a : ℝ) :
    ¬Expensive T (R (classical.fit T)) r a := by
  intro hx
  exact Pair.no_atlas_expensive ht (by norm_num [classical]) (by norm_num [classical])
    (canonical_location T ht) (t:=r) (a:=a) hx

theorem complete_step (ht : T ∈ classical.canonical) {r a : ℝ}
    (hi : IncomingData T (R (classical.fit T)) r a) (ha : a ≤ 41) :
    ∃ q b, Step T (R (classical.fit T)) a q b :=
  (local_start_all T ht hi ha).resolve_right (no_exception ht r a)

def AllIncoming (T : ℝ → ℝ) : Prop :=
  let f := R (classical.fit T)
  ∀ ⦃r a⦄, IncomingData T f r a →
    ∃ k ≤ 7, ∃ b, Chain T f k a b ∧ 41 < b ∧
      ∀ x ∈ Ico a b, Center f x → ∃! z : ℝ × ℝ, Step T f x z.1 z.2


end Wits.Gaussian.V14.Staircase.Central77
end
set_option pp.fullNames true
