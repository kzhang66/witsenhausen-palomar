/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Below27

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open FineGate.Force.Curved.Rows60Fine.Below
set_option maxHeartbeats 14000000
set_option maxRecDepth 45000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

/-- Exclusion on the full closed band in the first-passage formulation. -/
theorem low_band (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (25:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u) :
    R (p.fit T) u < 0.27 := by
  obtain ⟨s,i,j,k,y,w,hs,hS,_,hh,_,hn⟩ := closed_grid ht hp hk hi ha ho hq hu hc
  by_contra! hv
  exact not_lt_of_ge (risk_cell hh hv) (below27 hp (.late hs) hs hS hn)

/-- Drop the extra NearConclusion and FirstDeparture data from the negative
target. The resulting exclusion applies to every witness in Atlas.Seven. -/
theorem no_expensive (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (ha : 25 ≤ a) :
    ¬(a ≤ 28.75 ∧ IncomingData T (R (p.fit T)) r a ∧
      ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (R (p.fit T) a) ∧
      Reach T (R (p.fit T)) a q ∧
      ∃ u, Candidate T (R (p.fit T)) a q u ∧ 0.27 ≤ R (p.fit T) u) := by
  rintro ⟨hA,hi,_,_,hq,hl,hg,ho,_,hc,hv⟩
  exact not_lt_of_ge hv (low_band ht hp hk hi ⟨ha,hA⟩ ho hq (hl.trans_le hg) hc)

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
