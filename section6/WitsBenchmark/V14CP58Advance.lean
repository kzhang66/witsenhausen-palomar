/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP58ZeroReal
public import WitsBenchmark.V14CP58WideReal
public import WitsBenchmark.BWCP58North
public import WitsBenchmark.V14NewRapidRows40Upper27

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 9000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

theorem advance255 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hv : 0.27 ≤ R (p.fit T) u) :
    a < 20 ∧ q ∈ Ico (2.55:ℝ) 4.55 ∧ R (p.fit T) u < 0.70 := by
  have hA : a < 20 := by
    by_contra! he
    exact not_lt_of_ge hv (Rows40.actual27 ht hp hk hi ⟨he,ha⟩ ho hq hu hc)
  obtain ⟨hQ,_,_,_,hV,s,i,j,k,m,M,β,ξ,c,y,w,hs,he,hb,hr,hj,_,_,_,_,_,hK,_,hh,hn⟩ :=
    early70 ht hp hk hi hA ho hq hu hm hc hv
  refine ⟨hA,⟨?_,hQ.2⟩,hV⟩
  by_contra! hlt
  have hJ : j = 101 := by
    have he' := hh.qCell.1
    unfold node at he'
    have h : (j:ℝ) < 102 := by linarith only [he',hlt]
    have hh' : j < 102 := by exact_mod_cast h
    omega
  subst j
  by_cases hs0 : s=0
  · subst s
    exact CutBills.no_zero ht hp hk hi ho he hb hr hm hq hu hc hh hK hn
  by_cases hs1 : s ≤ 6
  · exact CutBills.no_wide hp hr (by omega) hs1 hK hn
  exact CutBills.north_strip hp hr (by omega) hs hK hn

theorem below255 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (h : q < 2.55) :
    R (p.fit T) u < 0.27 := by
  by_contra! hv
  exact not_lt_of_ge (advance255 ht hp hk hi ha ho hq hu hm hc hv).2.1.1 h
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
