/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14NewRapidRowsLowerResult_T
public import WitsBenchmark.V14NewRapidRowsLowerDebit_T
public import WitsBenchmark.V14CP87Risk

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Pair
open Parameters Local Local.Low TableBound Trace Packet PacketEstimate Central Saving.Near
open CutBills CutBills.Fine.Credit Gain.RowsDebit
set_option maxHeartbeats 30000000
set_option maxRecDepth 62000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {T f : ℝ → ℝ} {b t a q u : ℝ}

theorem fortytwo_of_marks (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t a)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hv : 0.27 ≤ R (p.fit T) u) (hd : 4.11 < u-a)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal a (R (p.fit T) a)) :
    0.42 ≤ R (p.fit T) u := by
  by_contra! hr
  have hcut := thirtyfive_of_marks ht hp hk hi ho hc he hm hv hd hq hu
  have hq' : 1.2 < q := by linarith only [hq.1]
  have ha : a ∈ Ico (10:ℝ) 18.5 := by
    refine ⟨by linarith only [hi.first],?_⟩
    by_contra! hx
    exact not_lt_of_ge hv (Rows34.actual27 ht hp hk hi ⟨hx,by linarith only [he]⟩ ho hq' hu hc)
  have hl := Polish.jump40 ht hp hk hi ho hc he hd hr hq
  have hD := distance42 hc hd hq hr hl
  have hg : ((40:ℕ):ℝ)/10 ≤ u-leftSignal T (a+q) := by
    norm_num
    linarith only [hl,hc.gap]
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
  have hkl : 35 ≤ k := by
    have h : (34:ℝ) < k := by linarith only [hcut,hb.2]
    have h' : 34 < k := by exact_mod_cast h
    omega
  have hku : k < 42 := by
    exact_mod_cast (show (k:ℝ) < 42 by linarith only [hr,hb.1])
  obtain ⟨_,hJ,hij,hU,_⟩ := early_limits hp hrow (by omega) (by omega) hn
  have hj : 109 ≤ j := by
    have h := hh.qCell.2
    unfold node at h
    have h' : 108 < j := by exact_mod_cast (show (108:ℝ) < j by linarith only [h,hq.1])
    omega
  rcases lt_or_ge s 5 with h₅|h₅
  · have hx : |a| ≤ 11.40 := by
      rw [abs_of_nonneg (by linarith only [ha.1] : (0:ℝ) ≤ a)]
      have h := hs.2
      unfold centerHi centerLo at h
      linarith only [h,show (s:ℝ) ≤ 4 by exact_mod_cast (show s ≤ 4 by omega)]
    have hC : R (p.fit T) a < ((6400:ℕ):ℝ)/40000 := by
      norm_num
      linarith only [hm.1 hx]
    have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC hD hl hg
    rcases show k=35 ∨ k=36 ∨ k=37 ∨ k=38 ∨ k=39 ∨ k=40 ∨ k=41 by omega with h'|h'|h'|h'|h'|h'|h' <;> subst k
    · exact closed35x0 hp h (by omega) (by omega)
    · exact closed36x0 hp h (by omega) (by omega)
    · exact closed37x0 hp h (by omega) (by omega)
    · exact closed38x0 hp h (by omega) (by omega)
    · exact closed39x0 hp h (by omega) (by omega)
    · exact closed40x0 hp h (by omega) (by omega)
    exact closed41x0 hp h (by omega) (by omega)
  have hC : R (p.fit T) a < ((8800:ℕ):ℝ)/40000 := by
    norm_num
    linarith only [hi.risk]
  have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC hD hl hg
  rcases show k=35 ∨ k=36 ∨ k=37 ∨ k=38 ∨ k=39 ∨ k=40 ∨ k=41 by omega with h'|h'|h'|h'|h'|h'|h' <;> subst k
  · exact closed35x5 hp h h₅ (by omega)
  · exact closed36x5 hp h h₅ (by omega)
  · exact closed37x5 hp h h₅ (by omega)
  · exact closed38x5 hp h h₅ (by omega)
  · exact closed39x5 hp h h₅ (by omega)
  · exact closed40x5 hp h h₅ (by omega)
  exact closed41x5 hp h h₅ (by omega)

/-- This statement retains all the original branch data. Its extra conditions follow
from actual candidate estimates, with no lower price bound in the site definition. -/
def residual42 (T f : ℝ → ℝ) (t a : ℝ) : Prop :=
  a < 18.5 ∧ Bound68.Residual T f t a ∧
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
      NearConclusion f a L ∧ FirstDeparture f a L q ∧ Reach T f a q ∧
      q ∈ Ico (2.725:ℝ) 4.55 ∧
      ∃ u, Candidate T f a q u ∧ f u ∈ Ico (0.42:ℝ) 0.70 ∧
        4.11 < u-a ∧ 3.5 ≤ u-leftSignal T (a+q) ∧ deriv f u ≤ -0.008




end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Pair
end
