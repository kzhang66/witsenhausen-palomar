/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP61Force
public import WitsBenchmark.BWCP61Chain
public import WitsBenchmark.V14CP60Sweep

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit
open Parameters Local Local.Low Trace Packet Central Saving.Near
set_option maxHeartbeats 18000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {s A J b D z K Q C : ℕ} {a q r u m M β ξ c : ℝ}

theorem size_limit (hc : Candidate T (R (p.fit T)) a q u)
    (hv : 0.27 ≤ R (p.fit T) u) (hq : 0 ≤ q)
    (hQ : q ≤ (Q:ℝ)/1000) (hC : R (p.fit T) a < (C:ℝ)/1000)
    (hD : Q ≤ D) (h : Q^2+25000*C ≤ (D-Q)^2+25000*270) :
    u-a < (D:ℝ)/1000 := by
  apply lt_of_not_ge
  intro hx
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast [Nat.cast_sub hD] at h'
  have hh : (Q:ℝ) ≤ D := by exact_mod_cast hD
  have h₁ := pow_le_pow_left₀ hq hQ 2
  have h₂ := pow_le_pow_left₀ (by linarith only [hh] : 0 ≤ ((D:ℝ)-Q)/1000)
    (by linarith only [hx,hQ] : ((D:ℝ)-Q)/1000 ≤ u-(a+q)) 2
  linarith only [hv,hC,hc.high,h',h₁,h₂]

theorem pay (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (ha : centerLo A ≤ a) (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : node J ≤ q) (hc : Candidate T (R (p.fit T)) a q u)
    (hl : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hm : (width b:ℝ)/40 ≤ m) (hw : β=(b:ℝ)/40)
    (hK : 468 ≤ K) (hj : leftSignal T (a+q)-a ≤ (K:ℝ)/1000)
    (hQ : q ≤ (Q:ℝ)/1000) (hC : R (p.fit T) a < (C:ℝ)/1000)
    {steps : List ℕ} (h : Proof A J b z Q K C D steps) : False := by
  obtain ⟨h₀,hz,hz',hD,hv',hW⟩ := h
  have hM := Numeric.mass (p:=p) (s:=A) (j:=J) hp h₀ hm hz'
  have h₁ := size_limit hc hv (by linarith only [ho.lower]) hQ hC hD hv'
  obtain ⟨l,w,hx,hd⟩ := find hW
    (by norm_num;linarith only [hl] : ((4025:ℕ):ℝ)/1000 ≤ u-a) h₁
  exact reject ht hp hk hi ho ha hb hq hc hK hd hM hz hw hj hQ hC hx

theorem fourth_strip (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hb : Bands a (a-r) (centerHi s) m M β ξ c)
    (hq : q ∈ Ico (2.60:ℝ) 2.625) (hc : Candidate T (R (p.fit T)) a q u)
    (hu : 4.025 ≤ u-a) (hv : 0.27 ≤ R (p.fit T) u)
    (hr : RowCode s m M β ξ c) (hs : s < 40) : False := by
  obtain ⟨b,hw,rfl,rfl,rfl,rfl,rfl⟩ := CP50Entry.unpack hr
  simp only [CP50Entry.bands,if_pos hs,List.mem_cons,List.not_mem_nil,or_false] at hw
  have hm₀ : (width b:ℝ)/40 ≤ (CP50Entry.width b:ℝ)/40 := le_rfl
  have hq' : node 104 ≤ q := by norm_num [node];linarith only [hq.1]
  have hQ : q ≤ ((2625:ℕ):ℝ)/1000 := by norm_num;linarith only [hq.2]
  have hj : leftSignal T (a+q)-a ≤ ((473:ℕ):ℝ)/1000 := by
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
    have H {z D : ℕ} {steps : List ℕ} (he : Proof 0 104 b z 2625 473 170 D steps) :=
      pay ht hp hk hi ho ha hb hq' hc hu hv hm₀ rfl (by decide) hj hQ hC he
    rcases hw with rfl|rfl|rfl
    · exact H sweep0x5
    · exact H sweep0x7
    exact H sweep0x10
  have ha : centerLo 7 ≤ a := by norm_num [centerLo];linarith only [h]
  have hC : R (p.fit T) a < ((220:ℕ):ℝ)/1000 := by linarith only [hi.risk]
  have H {z D : ℕ} {steps : List ℕ} (he : Proof 7 104 b z 2625 473 220 D steps) :=
    pay ht hp hk hi ho ha hb hq' hc hu hv hm₀ rfl (by decide) hj hQ hC he
  rcases hw with rfl|rfl|rfl
  · exact H sweep7x5
  · exact H sweep7x7
  exact H sweep7x10
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 12000000
set_option maxRecDepth 52000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {r a q u : ℝ}

theorem advance2625 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (hv : 0.27 ≤ R (p.fit T) u) :
    a < 20 ∧ q ∈ Ico (2.625:ℝ) 4.55 ∧ R (p.fit T) u < 0.70 := by
  obtain ⟨hA,hQ,hv'⟩ := advance260 ht hp hk hi ha ho hq hu hm hc hv
  refine ⟨hA,⟨?_,hQ.2⟩,hv'⟩
  by_contra! hlt
  have hx := (early_gap ht hp hk hi hA ho hq hu hm hc hv).1
  obtain ⟨_,_,_,_,_,s,i,j,k,m,M,β,ξ,c,y,w,hs,_,hb,hr,_⟩ :=
    early70 ht hp hk hi hA ho hq hu hm hc hv
  exact CutBills.Fine.Credit.fourth_strip ht hp hk hi ho hm hb ⟨hQ.1,hlt⟩ hc hx hv hr hs
theorem below2625 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 28.75)
    (ho : Reach T (R (p.fit T)) a q) (hq : 1.2 < q)
    (hu : q < goal a (R (p.fit T) a))
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hc : Candidate T (R (p.fit T)) a q u) (h : q < 2.625) :
    R (p.fit T) u < 0.27 := by
  by_contra! hv
  exact not_lt_of_ge (advance2625 ht hp hk hi ha ho hq hu hm hc hv).2.1.1 h
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen
