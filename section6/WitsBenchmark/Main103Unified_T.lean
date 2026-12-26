/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Main89Reach_T
public import WitsBenchmark.Main96Chain_M
public import WitsBenchmark.CP94FirstRising
public import WitsBenchmark.P94LinkEntire

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate Saving.Near
open Geo.OuterTrial.FineGate Geo.OuterTrial.FineGate.Force.Curved.Screen
open Geo.Opening.IntegerFront.ConeLaw.Next.Each.Sharp.Atlas
set_option maxHeartbeats 10000000
set_option maxRecDepth 48000
set_option autoImplicit false
set_option Elab.async false
variable {S T h : ℝ → ℝ} {a b r : ℝ}

theorem all_exteriors103 (ht : T ∈ classical.canonical) :
    FirstExterior T (R (classical.fit T)) := by
  have hk : classical.k = 0.2 := by norm_num [classical]
  have hσ : classical.σ = 5 := by norm_num [classical]
  exact first_from_charges ht hσ hk (E5.located ht hk hσ).1 (canonical_main T ht)
    (P1B94.linked_entire hσ) (verified_first_rising ht hσ hk)

theorem all_passages103 : ∀ T ∈ classical.canonical, Passage classical T := by
  intro T ht
  obtain ⟨x,a,b,_,l,r,hx,hj,e,_⟩ := (canonical_main T ht).2.2
  obtain ⟨entered,_,_⟩ := first_identified hx hj e (all_exteriors103 ht)
  exact passage95_of_entry ht (anchor95_of_junction hx hj e) entered
    (fun _ _ hi ha => complete_step ht hi ha)

theorem both_tails103 (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum) :
    TailCount96 S ∧ TailCount96 (Remote.flipLaw S) :=
  both_counts96 ha ho all_passages103


end Wits.Gaussian.V14.Staircase.Central77
end
set_option pp.fullNames true
