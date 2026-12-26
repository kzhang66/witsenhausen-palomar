/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14NewRapidRows60Quoted
public import WitsBenchmark.V14NewRapidRows60Pay
public import WitsBenchmark.V14NewRapidRows60Geometry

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

theorem reject_hit (hp : p.σ=5) (hd : j+2 ≤ i) (hi : i ≤ 416)
    (h : Hit (10000+250*s+25*j) (i-j) k (5*i-(j+1)))
    (hn : Necessary p false s i j k m L β ξ c y w) : False := by
  obtain ⟨_,hq,hg⟩ := unpaid hp hd hi h hn
  exact hg (listed_price hq)

theorem risk_small (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 60 ≤ s)
    (hS : s < 75) (hK : k < 43) (hJ : j ≤ 180)
    (hn : Necessary p false s i j k m L β ξ c y w) : k < 27 := by
  by_contra! hk
  have hd := displacement hp hr hs hK (by omega) hn
  have hc := gate_cap hn.gate hJ (by omega)
  obtain ⟨_,hz,hi,h⟩ := real_width_hit hp hr hs hS hk hK (by omega) hc hn
  exact reject_hit hp (by omega) hi h hn

theorem small_control (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ∈ Ico (25:ℝ) 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a)) (hc : Candidate T (R (p.fit T)) a q u)
    (hv : R (p.fit T) u < 0.43)
    (hc' : q < 4.525 ∨ q < 5.025 ∧ R (p.fit T) u + 0.04*(u-(a+q))^2 < 1.0404) :
    R (p.fit T) u < 0.27 := by
  by_contra! hv'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hd,hi',_,_,_,hn,h⟩ :=
    expensive_hit ht hp hk hi ha ho hq hu hc ⟨hv',hv⟩ hc'
  exact reject_hit hp (by omega) hi' h hn

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
