/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP63Sweep
public import WitsBenchmark.BWCP64Boxes_M
public import WitsBenchmark.V14CP64Actual

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
open Parameters Local Local.Low Trace Packet Central Saving.Near
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b D z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

theorem strip108 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : q ∈ Ico (2.70:ℝ) 2.725) (hc : Candidate T (R (p.fit T)) a q u)
    (hu : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hr : RowCode s m M β ξ c) (hs : s < 40) : False := by
  obtain ⟨b,hw,rfl,rfl,rfl,rfl,rfl⟩ := CP50Entry.unpack hr
  simp only [CP50Entry.bands,if_pos hs,List.mem_cons,List.not_mem_nil,or_false] at hw
  have hm₀ : (width b:ℝ)/40 ≤ (CP50Entry.width b:ℝ)/40 := le_rfl
  have hq' : node 108 ≤ q := by norm_num [node];linarith only [hq.1]
  have hQ : q ≤ ((2725:ℕ):ℝ)/1000 := by norm_num;linarith only [hq.2]
  have hj : leftSignal T (a+q)-a ≤ ((491:ℕ):ℝ)/1000 := by
    have hx := hc.gap
    rw [Saving.Near.rate,if_pos (by linarith only [hq.2] : q ≤ 3)] at hx
    push_cast
    linarith only [hx,hq.2]
  rcases le_total a 11.75 with h|h
  · have ha : centerLo 0 ≤ a := by norm_num [centerLo];linarith only [hi.first]
    have h₁ : |a| ≤ 11.80 := by
      rw [abs_of_nonneg (by linarith only [hi.first] : (0:ℝ) ≤ a)]
      linarith only [h]
    have hC : R (p.fit T) a < ((170:ℕ):ℝ)/1000 := by linarith only [hm.2.1 h₁]
    have H {z w B D : ℕ} {steps : List (ℕ × ℕ)} (he : Grid 0 108 b z w B 2725 491 170 D steps) :=
      payment ht hp hk hi ho ha hb hq' hc hu hv hm₀ rfl (by decide) hj hQ hC he
    rcases hw with rfl|rfl|rfl
    · exact H case108_0x5
    · exact H case108_0x7
    exact H case108_0x10
  have ha : centerLo 7 ≤ a := by norm_num [centerLo];linarith only [h]
  have hC : R (p.fit T) a < ((220:ℕ):ℝ)/1000 := by linarith only [hi.risk]
  have H {z w B D : ℕ} {steps : List (ℕ × ℕ)} (he : Grid 7 108 b z w B 2725 491 220 D steps) :=
    payment ht hp hk hi ho ha hb hq' hc hu hv hm₀ rfl (by decide) hj hQ hC he
  rcases hw with rfl|rfl|rfl
  · exact Credit.Projection.short_108 ht hp hk hi ho ha hb hq' hc hu hv hj hQ hC
  · exact H case108_7x7
  exact H case108_7x10
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 12000000
set_option maxRecDepth 52000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

theorem advance2725 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hv : 0.27 ≤ R (p.fit T) u) :
    a < 20 ∧ q ∈ Ico (2.725:ℝ) 4.55 ∧ R (p.fit T) u < 0.70 := by
  obtain ⟨hA,hQ,hv'⟩ := advance270 ht hp hk hi ha ho hq hu hm hc hv
  refine ⟨hA,⟨?_,hQ.2⟩,hv'⟩
  by_contra! hlt
  have hx := (early_gap ht hp hk hi hA ho hq hu hm hc hv).1
  obtain ⟨_,_,_,_,_,s,i,j,k,m,M,β,ξ,c,y,w,hs,_,hb,hr,_⟩ :=
    early70 ht hp hk hi hA ho hq hu hm hc hv
  exact CutBills.Fine.Credit.Weighted.strip108 ht hp hk hi ho hm hb ⟨hQ.1,hlt⟩ hc hx hv hr hs
theorem below2725 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (h : q < 2.725) :
    R (p.fit T) u < 0.27 := by
  by_contra! hv
  exact not_lt_of_ge (advance2725 ht hp hk hi ha ho hq hu hm hc hv).2.1.1 h
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
