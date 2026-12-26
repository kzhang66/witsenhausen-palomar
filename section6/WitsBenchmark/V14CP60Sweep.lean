/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP60Rate
public import WitsBenchmark.BWCP60Windows
public import WitsBenchmark.V14CP59Physical

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine
open Parameters Local Local.Low Trace Packet Central Saving.Near
set_option maxHeartbeats 22000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s b z : ℕ} {a q r u m M β ξ c : ℝ}

theorem check_windows (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : 11.75 ≤ a) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : q ∈ Ico (2.575:ℝ) 2.60) (hc : Candidate T (R (p.fit T)) a q u)
    (hu : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hm : (width b:ℝ)/40 ≤ m) (hw : β=(b:ℝ)/40)
    {hs : List ℕ} (he : Windows b z hs) : False := by
  obtain ⟨h₀,hz,hz',hW⟩ := he
  have hM := Numeric.mass (p:=p) (s:=7) (j:=103) hp h₀ hm hz'
  have h₁ : centerLo 7 ≤ a := by norm_num [centerLo];linarith only [ha]
  obtain ⟨l,h,hl,hg,hd⟩ := locate hW le_rfl
    (by norm_num;linarith only [hu] : ((4025:ℕ):ℝ)/1000 ≤ u-a) (signal_limit hi hq hc hv)
  exact fine_reject ht hp hk hi ho h₁ hb hq hc hl hd hM hz hw hg

theorem third_strip (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : 11.75 ≤ a) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : q ∈ Ico (2.575:ℝ) 2.60) (hc : Candidate T (R (p.fit T)) a q u)
    (hu : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hr : RowCode s m M β ξ c) (hs : s < 40) : False := by
  obtain ⟨b,hw,rfl,rfl,rfl,rfl,rfl⟩ := CP50Entry.unpack hr
  simp only [CP50Entry.bands,if_pos hs,List.mem_cons,List.not_mem_nil,or_false] at hw
  have hm₀ : (width b:ℝ)/40 ≤ (CP50Entry.width b:ℝ)/40 := le_rfl
  have H {z : ℕ} {steps : List ℕ} (he : Windows b z steps) :=
    check_windows ht hp hk hi ho ha hb hq hc hu hv hm₀ rfl he
  rcases hw with rfl|rfl|rfl
  · exact H win5
  · exact H win7
  exact H win10
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 12000000
set_option maxRecDepth 52000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

theorem advance260 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hv : 0.27 ≤ R (p.fit T) u) :
    a < 20 ∧ q ∈ Ico (2.60:ℝ) 4.55 ∧ R (p.fit T) u < 0.70 := by
  obtain ⟨hA,hQ,hne,hv'⟩ := advance2575 ht hp hk hi ha ho hq hu hm hc hv
  refine ⟨hA,⟨?_,hQ.2⟩,hv'⟩
  by_contra! hlt
  have h₀ : 11.75 ≤ a := le_of_not_gt (fun hh => not_le_of_gt hlt (hne hh))
  have hx := (early_gap ht hp hk hi hA ho hq hu hm hc hv).1
  obtain ⟨_,_,_,_,_,s,i,j,k,m,M,β,ξ,c,y,w,hs,_,hb,hr,_⟩ :=
    early70 ht hp hk hi hA ho hq hu hm hc hv
  exact CutBills.Fine.third_strip ht hp hk hi ho h₀ hb ⟨hQ.1,hlt⟩ hc hx hv hr hs
theorem below260 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (h : q < 2.60) :
    R (p.fit T) u < 0.27 := by
  by_contra! hv
  exact not_lt_of_ge (advance260 ht hp hk hi ha ho hq hu hm hc hv).2.1.1 h
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
