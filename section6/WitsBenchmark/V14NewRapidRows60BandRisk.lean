/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Closed
public import WitsBenchmark.V14NewRapidRows60Exclude

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 35000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s i j k : ℕ} {m L β ξ c y w q : ℝ}
variable {T : ℝ → ℝ} {r a u : ℝ}

theorem band_risk (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hS : s < 75) (hK : k < 43)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 27 := by
  by_contra! hk
  obtain ⟨_,_,hd,hi,h⟩ := bounded_hit hp hr hs hS hk hK hn
  exact reject_hit hp (by omega) hi h hn

theorem band_control (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Icc (25:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u)
    (hv : 0.27 ≤ R (p.fit T) u) :
    0.43 ≤ R (p.fit T) u := by
  by_contra! hv'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hJ,hd,hi',_,_,_,hn,h⟩ :=
    closed_hit ht hp hk hi ha ho hq hu hc ⟨hv,hv'⟩
  exact reject_hit hp (by omega) (by omega) h hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
