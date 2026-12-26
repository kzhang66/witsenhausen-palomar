/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14NewRapidRows34Upper27
public import WitsBenchmark.V14CP77Gate
public import WitsBenchmark.V14CP79Lift
public import WitsBenchmark.V14CP68Atlas
public import WitsBenchmark.V14CP83Lower
public import WitsBenchmark.V14NewRapidRowsLowerSchedule_T
public import WitsBenchmark.V14CP86Risk

@[expose] public section

/- Link -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Pair
open Parameters Local Local.Low TableBound Trace Packet PacketEstimate Saving.Near
open CutBills.Fine.Credit
set_option maxHeartbeats 12000000
set_option maxRecDepth 52000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {T f : ℝ → ℝ} {b t a q u : ℝ}

/-- Any actual candidate that violates the strict 0.27 bound lies beyond these cutoffs. -/
def higherCut (a : ℝ) : ℝ := if a < 13 then 0.29 else 0.32

theorem higher_above (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t a)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : a ∈ Ico (13:ℝ) 20)
    (hv : 0.27 ≤ R (p.fit T) u) (hd : 4.11 < u-a)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal a (R (p.fit T) a)) :
    0.32 ≤ R (p.fit T) u := by
  by_contra! hr
  rcases lt_or_ge (R (p.fit T) u) 0.29 with h|h
  · obtain ⟨_,hg,hD⟩ := Drift.gap46 ht hp hk hi ho hc ha hd h hq
    exact Gain.RowsLower.exclude_low ht hp hk hi ho hc ha ⟨hv,h⟩ hq hu hg hD
  obtain ⟨_,hg,hD⟩ := High.gap44 ht hp hk hi ho hc ha hd hr hq
  have hD' : 1.25 ≤ u-(a+q) := by linarith only [hD]
  rcases lt_or_ge (R (p.fit T) u) 0.31 with h'|h'
  · exact Gain.RowsLower.exclude_next44 ht hp hk hi ho hc ha ⟨h,h'⟩ hq hu hg.le hD'
  exact Gain.RowsLower.exclude_top44 ht hp hk hi ho hc ha ⟨h',hr⟩ hq hu hg.le hD'

theorem higher_of_marks (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t a)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hv : 0.27 ≤ R (p.fit T) u) (hd : 4.11 < u-a)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal a (R (p.fit T) a)) :
    higherCut a ≤ R (p.fit T) u := by
  unfold higherCut
  split
  · rename_i ha
    by_contra! hr
    obtain ⟨hl,_,hg,hD⟩ := Refine.early44 ht hp hk hi ho hc he hd hr hq
    exact Gain.RowsCredit.exclude_early ht hp hk hi ho hc
      ⟨by linarith only [hi.first],ha⟩ hm ⟨hv,hr⟩ hq hu
      (fun h => (hl h).2.le) hg.le hD.le
  rename_i ha
  exact higher_above ht hp hk hi ho hc ⟨le_of_not_gt ha,he⟩ hv hd hq hu

/-- This statement retains all the original branch data. Its extra conditions follow
from actual candidate estimates, with no lower price bound in the site definition. -/
def higherResidual (T f : ℝ → ℝ) (t a : ℝ) : Prop :=
  a < 18.5 ∧ Bound68.Residual T f t a ∧
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
      NearConclusion f a L ∧ FirstDeparture f a L q ∧ Reach T f a q ∧
      q ∈ Ico (2.725:ℝ) 4.55 ∧
      ∃ u, Candidate T f a q u ∧ f u ∈ Ico (higherCut a) 0.70 ∧
        4.11 < u-a ∧ 3.5 ≤ u-leftSignal T (a+q) ∧ deriv f u ≤ -0.008




end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Pair
end

/- Result -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Pair
open Parameters Local Local.Low TableBound Trace Packet PacketEstimate Central Saving.Near
open CutBills CutBills.Fine.Credit Gain.RowsCredit
set_option maxHeartbeats 30000000
set_option maxRecDepth 62000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {T f : ℝ → ℝ} {b t a q u : ℝ}

theorem thirtyfive_of_marks (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) t a)
    (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (he : a < 20)
    (hm : Marked.ThreeBounds (R (p.fit T)) a)
    (hv : 0.27 ≤ R (p.fit T) u) (hd : 4.11 < u-a)
    (hq : q ∈ Ico (2.725:ℝ) 4.55) (hu : q < goal a (R (p.fit T) a)) :
    0.35 ≤ R (p.fit T) u := by
  by_contra! hr
  have hcut := higher_of_marks ht hp hk hi ho hc he hm hv hd hq hu
  have hq' : 1.2 < q := by linarith only [hq.1]
  have ha : a ∈ Ico (10:ℝ) 18.5 := by
    refine ⟨by linarith only [hi.first],?_⟩
    by_contra! hx
    exact not_lt_of_ge hv (Rows34.actual27 ht hp hk hi ⟨hx,by linarith only [he]⟩ ho hq' hu hc)
  have hl := Polish.jump42 ht hp hk hi ho hc he hd hr hq
  have hD := distance35 hc hd hq hr hl
  have hg : ((42:ℕ):ℝ)/10 ≤ u-leftSignal T (a+q) := by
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
  have hkl : 29 ≤ k := by
    have h : (28:ℝ) < k := by
      unfold higherCut at hcut
      split at hcut <;> linarith only [hcut,hb.2]
    have h' : 28 < k := by exact_mod_cast h
    omega
  have hku : k < 35 := by
    exact_mod_cast (show (k:ℝ) < 35 by linarith only [hr,hb.1])
  have hlate (h : 12 ≤ s) : 32 ≤ k := by
    have h' := hs.1
    unfold centerLo at h'
    have h'': 13 ≤ a := by
      linarith only [h',show (12:ℝ) ≤ s by exact_mod_cast h]
    rw [higherCut,if_neg (not_lt.mpr h'')] at hcut
    have hk' : 31 < k := by
      exact_mod_cast (show (31:ℝ) < k by linarith only [hcut,hb.2])
    omega
  have hearly (h : k < 32) : s ≤ 11 := by
    by_contra! hg'
    have := hlate (by omega)
    omega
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
    rcases lt_or_ge k 31 with h31|h31
    · have hV : R (p.fit T) u < 0.31 := by
        have h : (k:ℝ) ≤ 30 := by exact_mod_cast (show k ≤ 30 by omega)
        linarith only [h,hb.2]
      have hg' : ((43:ℕ):ℝ)/10 ≤ u-leftSignal T (a+q) := by
        norm_num
        linarith only [Polish.jump43 ht hp hk hi ho hc he hd hV hq,hc.gap]
      have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC hD hl hg'
      rcases show k=29 ∨ k=30 by omega with h'|h' <;> subst k
      · exact closed29x0 hp h (by omega) (by omega)
      exact closed30x0 hp h (by omega) (by omega)
    have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC hD hl hg
    rcases show k=31 ∨ k=32 ∨ k=33 ∨ k=34 by omega with h'|h'|h'|h' <;> subst k
    · exact closed31x0 hp h (by omega) (by omega)
    · exact closed32x0 hp h (by omega) (by omega)
    · exact closed33x0 hp h (by omega) (by omega)
    exact closed34x0 hp h (by omega) (by omega)
  have hC : R (p.fit T) a < ((8800:ℕ):ℝ)/40000 := by
    norm_num
    linarith only [hi.risk]
  have h := issue ht hp hk hi ho hc hs hh (by omega) hj hJ hU hC hD hl hg
  rcases show k=29 ∨ k=30 ∨ k=31 ∨ k=32 ∨ k=33 ∨ k=34 by omega with h'|h'|h'|h'|h'|h' <;> subst k
  · exact closed29x5 hp h h₅ (hearly (by decide))
  · exact closed30x5 hp h h₅ (hearly (by decide))
  · exact closed31x5 hp h h₅ (hearly (by decide))
  · exact closed32x5 hp h h₅ (by omega)
  · exact closed33x5 hp h h₅ (by omega)
  exact closed34x5 hp h h₅ (by omega)

/-- This statement retains all the original branch data. Its extra conditions follow
from actual candidate estimates, with no lower price bound in the site definition. -/
def residual35 (T f : ℝ → ℝ) (t a : ℝ) : Prop :=
  a < 18.5 ∧ Bound68.Residual T f t a ∧
    ∃ L q, 1.2 < q ∧ q < L ∧ L ≤ goal a (f a) ∧
      NearConclusion f a L ∧ FirstDeparture f a L q ∧ Reach T f a q ∧
      q ∈ Ico (2.725:ℝ) 4.55 ∧
      ∃ u, Candidate T f a q u ∧ f u ∈ Ico (0.35:ℝ) 0.70 ∧
        4.11 < u-a ∧ 3.5 ≤ u-leftSignal T (a+q) ∧ deriv f u ≤ -0.008




end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.Screen.Pair
end
