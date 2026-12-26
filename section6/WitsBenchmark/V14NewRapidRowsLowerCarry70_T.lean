/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP91Risk
public import WitsBenchmark.V14NewRapidRowsLowerCarry44_T
public import WitsBenchmark.V14NewRapidRowsLowerTally47
public import WitsBenchmark.V14NewRapidRowsLowerTally52
public import WitsBenchmark.V14NewRapidRowsLowerTally59
public import WitsBenchmark.V14NewRapidRowsLowerTally69

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Pair
open Parameters Local Local.Low TableBound Trace Packet PacketEstimate Central Saving.Near
open CutBills CutBills.Fine.Credit Gain.RowsReserve
set_option maxHeartbeats 30000000
set_option maxRecDepth 62000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {T f : ℝ → ℝ} {b t a q u : ℝ}

private theorem band44x0 {s i j k : ℕ} (hp : p.σ=5)
    (h : Conditions p s i j k 6400 37) (hkl : 44 ≤ k) (hku : k < 51)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False := by
  rcases show k=44 ∨ k=45 ∨ k=46 ∨ k=47 ∨ k=48 ∨ k=49 ∨ k=50 by omega with h'|h'|h'|h'|h'|h'|h' <;> subst k
  · exact closed44x0 hp h hs hS
  · exact closed45x0 hp h hs hS
  · exact closed46x0 hp h hs hS
  · exact closed47x0 hp h hs hS
  · exact closed48x0 hp h hs hS
  · exact closed49x0 hp h hs hS
  · exact closed50x0 hp h hs hS

private theorem band51x0 {s i j k : ℕ} (hp : p.σ=5)
    (h : Conditions p s i j k 6400 35) (hkl : 51 ≤ k) (hku : k < 70)
    (hs : 0 ≤ s) (hS : s ≤ 4) : False := by
  rcases show k=51 ∨ k=52 ∨ k=53 ∨ k=54 ∨ k=55 ∨ k=56 ∨ k=57 ∨ k=58 ∨ k=59 ∨ k=60 ∨ k=61 ∨ k=62 ∨ k=63 ∨ k=64 ∨ k=65 ∨ k=66 ∨ k=67 ∨ k=68 ∨ k=69 by omega with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> subst k
  · exact closed51x0 hp h hs hS
  · exact closed52x0 hp h hs hS
  · exact closed53x0 hp h hs hS
  · exact closed54x0 hp h hs hS
  · exact closed55x0 hp h hs hS
  · exact closed56x0 hp h hs hS
  · exact closed57x0 hp h hs hS
  · exact closed58x0 hp h hs hS
  · exact closed59x0 hp h hs hS
  · exact closed60x0 hp h hs hS
  · exact closed61x0 hp h hs hS
  · exact closed62x0 hp h hs hS
  · exact closed63x0 hp h hs hS
  · exact closed64x0 hp h hs hS
  · exact closed65x0 hp h hs hS
  · exact closed66x0 hp h hs hS
  · exact closed67x0 hp h hs hS
  · exact closed68x0 hp h hs hS
  · exact closed69x0 hp h hs hS

private theorem band44x5 {s i j k : ℕ} (hp : p.σ=5)
    (h : Conditions p s i j k 8800 37) (hkl : 44 ≤ k) (hku : k < 51)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False := by
  rcases show k=44 ∨ k=45 ∨ k=46 ∨ k=47 ∨ k=48 ∨ k=49 ∨ k=50 by omega with h'|h'|h'|h'|h'|h'|h' <;> subst k
  · exact closed44x5 hp h hs hS
  · exact closed45x5 hp h hs hS
  · exact closed46x5 hp h hs hS
  · exact closed47x5 hp h hs hS
  · exact closed48x5 hp h hs hS
  · exact closed49x5 hp h hs hS
  · exact closed50x5 hp h hs hS

private theorem band51x5 {s i j k : ℕ} (hp : p.σ=5)
    (h : Conditions p s i j k 8800 35) (hkl : 51 ≤ k) (hku : k < 70)
    (hs : 5 ≤ s) (hS : s ≤ 33) : False := by
  rcases show k=51 ∨ k=52 ∨ k=53 ∨ k=54 ∨ k=55 ∨ k=56 ∨ k=57 ∨ k=58 ∨ k=59 ∨ k=60 ∨ k=61 ∨ k=62 ∨ k=63 ∨ k=64 ∨ k=65 ∨ k=66 ∨ k=67 ∨ k=68 ∨ k=69 by omega with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> subst k
  · exact closed51x5 hp h hs hS
  · exact closed52x5 hp h hs hS
  · exact closed53x5 hp h hs hS
  · exact closed54x5 hp h hs hS
  · exact closed55x5 hp h hs hS
  · exact closed56x5 hp h hs hS
  · exact closed57x5 hp h hs hS
  · exact closed58x5 hp h hs hS
  · exact closed59x5 hp h hs hS
  · exact closed60x5 hp h hs hS
  · exact closed61x5 hp h hs hS
  · exact closed62x5 hp h hs hS
  · exact closed63x5 hp h hs hS
  · exact closed64x5 hp h hs hS
  · exact closed65x5 hp h hs hS
  · exact closed66x5 hp h hs hS
  · exact closed67x5 hp h hs hS
  · exact closed68x5 hp h hs hS
  · exact closed69x5 hp h hs hS

theorem seventy_of_marks (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t a)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hv : 0.27 ≤ R (p.fit T) u) (hd : 4.11 < u-a)
    (hgap : 3.5 ≤ u-leftSignal T (a+q))
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal a (R (p.fit T) a)) :
    0.70 ≤ R (p.fit T) u := by
  by_contra! hr
  have hcut := fortyfour_of_marks ht hp hk hi ho hc he hm hv hd hq hu
  have hq' : 1.2 < q := by linarith only [hq.1]
  have ha : a ∈ Ico (10:ℝ) 18.5 := by
    refine ⟨by linarith only [hi.first],?_⟩
    by_contra! hx
    exact not_lt_of_ge hv (Rows34.actual27 ht hp hk hi ⟨hx,by linarith only [he]⟩ ho hq' hu hc)
  let s := ⌊4*(a-10)⌋₊
  have hs : a ∈ Icc (centerLo s) (centerHi s) := by
    have h := Nat.floor_le (show 0 ≤ 4*(a-10) by linarith only [ha.1])
    have h' := Nat.lt_floor_add_one (4*(a-10))
    unfold centerHi centerLo s
    constructor <;> linarith only [h,h']
  have hS : s < 34 := by
    have h := hs.1
    unfold centerLo at h
    exact_mod_cast (show (s:ℝ) < 34 by linarith only [h,ha.2])
  have h₄ : s < 40 ↔ a < 20 := iff_of_true (by omega) he
  have h₆ : s < 60 ↔ a < 25 := iff_of_true (by omega) (by linarith only [he])
  obtain ⟨i,j,k,hh,_⟩ := every_candidate hc hi.risk hq' hu
  obtain ⟨m,M,β,ξ,c,hc'⟩ := band_select hi hs.2
  have hrow := row_code hc' h₄ h₆
  have hn := necessary ht hp hk hi ho (by omega : s < 124) hs hc' h₆ hm hq' hu hc hh
    (next:=false) (by simp)
  have hb := hh.vCell
  unfold floorV at hb
  have hkl : 44 ≤ k := by
    have h : (43:ℝ) < k := by linarith only [hcut,hb.2]
    have h' : 43 < k := by exact_mod_cast h
    omega
  have hku : k < 70 := by
    exact_mod_cast (show (k:ℝ) < 70 by linarith only [hr,hb.1])
  obtain ⟨_,hJ,hij,hU,_⟩ := early_limits hp hrow (by omega) (by omega) hn
  have hj : 109 ≤ j := by
    have h := hh.qCell.2
    unfold node at h
    have h' : 108 < j := by exact_mod_cast (show (108:ℝ) < j by linarith only [h,hq.1])
    omega
  have hsmall (h : k < 51) : 3.700 < u-a-Saving.Near.rate q*q := by
    have h₀ : (k:ℝ) ≤ 50 := by exact_mod_cast (show k ≤ 50 by omega)
    exact Polish.Plus.level51 ht hp hk hi ho hc he hd (by linarith only [hb.2,h₀]) hq
  rcases lt_or_ge s 5 with h₅|h₅
  · have hx : |a| ≤ 11.40 := by
      rw [abs_of_nonneg (by linarith only [ha.1] : (0:ℝ) ≤ a)]
      have h := hs.2
      unfold centerHi centerLo at h
      linarith only [h,show (s:ℝ) ≤ 4 by exact_mod_cast (show s ≤ 4 by omega)]
    have hC : R (p.fit T) a < ((6400:ℕ):ℝ)/40000 := by
      norm_num
      linarith only [hm.1 hx]
    by_cases hx51 : k < 51
    · have hg : ((37:ℕ):ℝ)/10 ≤ u-leftSignal T (a+q) := by
        norm_num
        linarith only [hsmall hx51,hc.gap]
      have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC (by omega) hd hsmall hg
      exact band44x0 hp h hkl hx51 (by omega) (by omega)
    have hg : ((35:ℕ):ℝ)/10 ≤ u-leftSignal T (a+q) := by
      norm_num
      linarith only [hgap]
    have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC (by omega) hd hsmall hg
    exact band51x0 hp h (by omega) hku (by omega) (by omega)
  have hC : R (p.fit T) a < ((8800:ℕ):ℝ)/40000 := by
    norm_num
    linarith only [hi.risk]
  by_cases hx51 : k < 51
  · have hg : ((37:ℕ):ℝ)/10 ≤ u-leftSignal T (a+q) := by
      norm_num
      linarith only [hsmall hx51,hc.gap]
    have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC (by omega) hd hsmall hg
    exact band44x5 hp h hkl hx51 h₅ (by omega)
  have hg : ((35:ℕ):ℝ)/10 ≤ u-leftSignal T (a+q) := by
    norm_num
    linarith only [hgap]
  have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC (by omega) hd hsmall hg
  exact band51x5 hp h (by omega) hku h₅ (by omega)

/-- The original atlas predicate is impossible at any site of a located fit. -/
theorem no_atlas_expensive (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hl : Location.Located (R (p.fit T))) :
    ¬Rows60.AtlasExpensive T (R (p.fit T)) t a := by
  intro h
  obtain ⟨ha,hi,L,q,hq,hq',hg,hn,hf,ho,hQ,u,hc,hv,_,hd,hj,_⟩ :=
    (Bound68.residual_by_e5 ht hp hk hl).mp h
  exact not_lt_of_ge (seventy_of_marks ht hp hk hi ho hc ha.2 (hl.vertex a hi.center)
    hv.1 hd hj hQ (hq'.trans_le hg)) hv.2


end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Pair
end
