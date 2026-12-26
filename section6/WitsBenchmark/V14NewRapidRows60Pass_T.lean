/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14NewRapidRows60NoExpensive

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
open FineGate.Force.Curved.Rows60Fine.Below
set_option maxHeartbeats 14000000
set_option maxRecDepth 45000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q : ℝ}


/-- The proposition in AtlasSeven.Expensive, reproduced literally so that
this branch can be verified without replaying the unrelated later rows. -/
def AtlasExpensive (T f : ℝ → ℝ) (r a : ℝ) : Prop :=
  a ≤ 28.75 ∧ IncomingData T f r a ∧ ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
    NearConclusion f a L ∧ FirstDeparture f a L q ∧ Reach T f a q ∧
    ∃ u, Candidate T f a q u ∧ 0.27 ≤ f u

theorem no_atlas_expensive (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (ha : 25 ≤ a) : ¬ AtlasExpensive T (R (p.fit T)) r a := by
  rintro ⟨hA,hi,L,q,hq,hl,hg,_,_,ho,u,hc,hv⟩
  exact no_expensive ht hp hk ha ⟨hA,hi,L,q,hq,hl,hg,ho,u,hc,hv⟩

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
