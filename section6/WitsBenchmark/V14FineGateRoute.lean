/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14FineGateCount
public import WitsBenchmark.V14SavingOuterChain

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open PacketEstimate
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {p : Parameters} {T f : ℝ → ℝ} {x l r a b q u : ℝ} {s i j k : ℕ}
variable {m L β ξ c y w : ℝ} {next : Bool}

theorem active_cell (ht : T ∈ p.canonical) (hr : R (p.fit T) a < 0.22)
    (hq : 1.2 < q) (hc : Candidate T (R (p.fit T)) a q u)
    (hb : TieBox i j k q (u-(a+q)) (R (p.fit T) u))
    (hn : Necessary p next s i j k m L β ξ c y w) :
    (j,i,k) ∈ cells s true := by
  obtain ⟨_,hi,_,hj,hu,hk⟩ := hn.indices
  have he : j < endJ s := by
    unfold endJ
    split
    · next hx =>
      have h := hn.early hx
      unfold node at h
      exact_mod_cast (show (j:ℝ) < 218 by linarith only [h])
    omega
  refine Finset.mem_filter.mpr ⟨?_,hn.gate,(capped_exact s i j k).mpr hn.upper,
    fun _ => levy_required ht hr hq hc hb⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hj,he⟩,
    Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hi,hn.gate.1⟩,Finset.mem_range.mpr hk⟩⟩

/-- Reduced numerical task. The second sweep may use firstOK, the first may not. -/
def Remaining (p : Parameters) (next : Bool) : Prop :=
  ∀ s < 124, ∀ i j k : ℕ, (j,i,k) ∈ cells s true →
    (if next then firstOK i j k ∧ ¬ secondOK s i j k else ¬ firstOK i j k) →
    ∀ (m L β ξ c : ℝ), RowCode s m L β ξ c →
    ∀ y w, ¬ Necessary p next s i j k m L β ξ c y w

theorem eliminate (h : Remaining p next)
    (hn : Necessary p next s i j k m L β ξ c y w)
    (hr : RowCode s m L β ξ c) (hm : (j,i,k) ∈ cells s true)
    (hp : next → TestOne i j k) :
    if next then TestTwo s i j k else TestOne i j k := by
  by_contra hb
  apply h s hn.indices.1 i j k hm _ m L β ξ c hr y w hn
  cases next
  · exact fun hf => hb ((first_exact i j k).mp hf)
  exact ⟨(first_exact i j k).mpr (hp rfl),fun hg => hb ((second_exact s i j k).mp hg)⟩

theorem exterior_of_remaining (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ha : a ≤ 41)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (h₁ : Remaining p false) (h₂ : Remaining p true) :
    ExteriorTests T (R (p.fit T)) r a := by
  have hk' : p.k^2=0.04 := by rw [hk]; norm_num
  obtain ⟨s,hs,he,h₄,h₆⟩ := center_grid_bands (by linarith only [hi.first] : 10 ≤ a) ha
  obtain ⟨m,M,β,ξ,c,hb⟩ := band_select hi he.2
  have row := row_code hb h₄ h₆
  refine ⟨Calc.limit_verified ht hk hp hi ha,?_,?_⟩
  · intro L q hq hq' hu hr hd u hc
    have ho := candidate_reach ht hk' hi hu hr hd
    have hq'' := hq'.trans_le hu
    obtain ⟨i,j,k,hh,hg,_⟩ := every_candidate hc hi.risk hq hq''
    have hn := necessary ht hp hk hi ho hs he hb h₆ hm hq hq'' hc hh
      (next:=false) (by simp)
    exact passes hh hg (eliminate h₁ hn row (active_cell ht hi.risk hq hc hh hn) (by simp))
  intro L q hq hq' hu hr hd hf _
  have ho := candidate_reach ht hk' hi hu hr hd
  have hq'' := hq'.trans_le hu
  have hc := actual_candidate ht hk' hi hr hd
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq hq''
  have hn (next : Bool) := necessary (next:=next) ht hp hk hi ho hs he hb h₆ hm hq hq'' hc hh
  have hf₁ : TestOne i j k :=
    eliminate h₁ (hn (next:=false) (by simp)) row (active_cell ht hi.risk hq hc hh (hn (next:=false) (by simp))) (by simp)
  exact second_pass he hh
    (eliminate h₂ (hn (next:=true) (fun _ => hf)) row (active_cell ht hi.risk hq hc hh (hn (next:=true) (fun _ => hf))) (fun _ => hf₁))


theorem advance_of_remaining (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hm : MarkedIncoming T (R (p.fit T)))
    (hj : ∀ r, JoinTwo T (R (p.fit T)) r)
    (h₁ : Remaining p false) (h₂ : Remaining p true) :
    Advances T (R (p.fit T)) :=
  using_checks ht hp (by rw [hk]; norm_num) hj fun r a hi ha =>
    exterior_of_remaining ht hp hk hi ha (hm r a hi ha) h₁ h₂

theorem cover_of_remaining (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hm : MarkedIncoming T (R (p.fit T)))
    (hj : ∀ r, JoinTwo T (R (p.fit T)) r)
    (h₁ : Remaining p false) (h₂ : Remaining p true)
    (hi : IncomingData T (R (p.fit T)) r a) :
    (∃ n ≤ 8, ∃ b, Chain T (R (p.fit T)) n a b ∧ 41 < b) ∧
    (∀ x ∈ Icc a 41, Center (R (p.fit T)) x →
      ∃! z : ℝ × ℝ, Step T (R (p.fit T)) x z.1 z.2) := by
  have hadv := advance_of_remaining ht hp hk hm hj h₁ h₂
  exact ⟨reaches_41 hadv hi,fun _ hx hc => all_after hadv hi hc hx⟩

theorem to_41 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hj : Junction (R (p.fit T)) x a l)
    (he : Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hs : PacketEstimate.Separated (R (p.fit T)) x a l)
    (hm : Locations (R (p.fit T))) (hn : Location.Located (R (p.fit T)))
    (hc : Saving.JoinOne T (R (p.fit T)) r)
    (hd : ∀ z, JoinTwo T (R (p.fit T)) z)
    (h₀ : Opening.Entire p) (h₁ : Remaining p false) (h₂ : Remaining p true) :
    let f := R (p.fit T)
    Saving.Entered f T a b r ∧ b ∈ Ioo (10.134:ℝ) 19.70 ∧
    IncomingData T f r b ∧
    (∃ n ≤ 8, ∃ v, Chain T f n b v ∧ 41 < v) ∧
    (∀ z ∈ Icc a 41, Center f z →
      (z=a ∧ Next f z b ∧ ExactlyTwo f z b r ∧ (∀ y ∈ Icc z b, Tie f y ↔ y=r)) ∨
      (b ≤ z ∧ ∃! w : ℝ × ℝ, Step T f z w.1 w.2)) := by
  obtain ⟨h,hu⟩ := Saving.Front.initial_advance ht hp hk hj he hr hs hm hn hc h₀
  have hb := successor_above hm he
  have hi := base_step h hb hu
  obtain ⟨hchain,hall⟩ := cover_of_remaining ht hp hk (incoming_marks hn) hd
    h₁ h₂ hi
  refine ⟨h,⟨hb,hu⟩,hi,hchain,?_⟩
  intro z hz hc'
  rcases hz.1.eq_or_lt with hza|hza
  · subst z
    exact Or.inl ⟨rfl,he.incoming.next,he.two,he.unique⟩
  have hl := he.incoming.next.2.2.2 z hc' hza
  exact Or.inr ⟨hl,hall z ⟨hl,hz.2⟩ hc'⟩

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate
