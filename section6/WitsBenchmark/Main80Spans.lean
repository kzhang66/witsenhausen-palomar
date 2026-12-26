/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main77Census

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T h : ℝ → ℝ} {a b l r x y : ℝ}

theorem cut_from_junction (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hj : Junction (R (p.fit T)) a b x) :
    Irremovable p S x := by
  apply (intrinsic_tie_iff ht he).mpr
  rw [show p.k^2=0.04 by rw [hk];norm_num]
  exact (hj.unique x hj.cut).mpr rfl

/-- Match the two cuts defining an analytic branch with the intrinsic
successive switches of the original law. -/
theorem consecutive_arc (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hm : MiddleBounds p S T (R (p.fit T)))
    (ha : Center (R (p.fit T)) a) (hi : |a| ≤ 4)
    (ha' : a ∈ Ioo l r) (hl : Irremovable p S l) (hr : Irremovable p S r)
    (hn : ∀ z ∈ Ioo l r, ¬ Irremovable p S z) :
    CentralArc S T (R (p.fit T)) l a r p := by
  obtain ⟨x,L,y,U,hj,hj',_,_,hw⟩ := hm.1 a ha hi
  have el : L=l := by
    rcases lt_trichotomy L l with h|e|h
    · exact ((hw.interior l ⟨h,ha'.1.trans hw.order.2⟩).2.1 hl).elim
    · exact e
    exact (hn L ⟨h,hw.order.1.trans ha'.2⟩ (cut_from_junction ht hk he hj)).elim
  have er : U=r := by
    rcases lt_trichotomy U r with h|e|h
    · exact (hn U ⟨ha'.1.trans hw.order.2,h⟩ (cut_from_junction ht hk he hj')).elim
    · exact e
    exact ((hw.interior r ⟨hw.order.1.trans ha'.2,h⟩).2.1 hr).elim
  rw [el,er] at hw
  exact hw

/-- The two quantitative exterior windows enclose either one full analytic
branch or two full analytic branches of a common canonical law. -/
def AnalyticCore (p : Parameters) (S T : ℝ → ℝ) : Prop :=
  ∃ u v l r : ℝ, u < -6.15 ∧ v < 0 ∧ 0 < l ∧ 6.15 < r ∧
    AdjacentWindow p S u v 4.2 5.843 ∧ AdjacentWindow p S l r 5.843 4.2 ∧
    ((∃ c, |c| ≤ 4 ∧ l-v ∈ Ioo (5.4:ℝ) 8 ∧ CentralArc S T (R (p.fit T)) v c l p) ∨
     ∃ q d c, q ∈ Ioo (-1.3:ℝ) 1.3 ∧ |d| ≤ 4 ∧ |c| ≤ 4 ∧
       q-v ∈ Ioo (5.4:ℝ) 8 ∧ l-q ∈ Ioo (5.4:ℝ) 8 ∧
       (∀ V, V =ᵐ[p.source] S → EssentialJump V q 5.843) ∧
       CentralArc S T (R (p.fit T)) v d q p ∧ CentralArc S T (R (p.fit T)) q c l p)

theorem spans_of_packets (hk : p.k=0.2) (hw : BothPackets p S h) :
    ∃ T ∈ p.canonical, S =ᵐ[p.source] T ∧ h =ᵐ[volume] p.fit T ∧ AnalyticCore p S T := by
  obtain ⟨T,ht,he,hh,_,hd,_,U,hu,hflip,he',hd',_⟩ := hw
  have hm := middle_of_packet ht hk he hd.core
  obtain ⟨c,l,r,hr⟩ := wing_of_middle ht hk he hm
  obtain ⟨d,v,u,hl⟩ := wing_of_middle hu hk he' (middle_of_packet hu hk he' hd'.core)
  have er : R (p.fit U) = fun x => R (p.fit T) (-x) := by
    obtain ⟨V,_,hv,hv'⟩ := Geo.reflected ht
    have ef : p.fit U = p.fit V := congrArg post (Measure.map_congr (hflip.trans hv.symm))
    rw [ef]
    exact funext hv'
  rw [er] at hl
  have hL := reverse_window hl.window
  have hv := (window_cuts hL).2
  have hℓ := (window_cuts hr.window).1
  have hd₀ := (center_reflected _ _).mp hl.center
  have hd₁ : |-d| ≤ 4 := by simpa only [abs_neg] using hl.inside
  have hdc := hr.last _ hd₀ hd₁
  refine ⟨T,ht,he,hh,-u,-v,l,r,by linarith only [hl.right.1],
    by linarith only [hl.left.1],hr.left.1,hr.right.1,hL,hr.window,?_⟩
  rcases core_pattern ht hk he hd.core hr hl with ⟨hs,hn⟩ | ⟨q,hq,hv',hl',hj,hn⟩
  · exact Or.inl ⟨c,hr.inside,hs,consecutive_arc ht hk he hm hr.center hr.inside
      ⟨by linarith only [hl.offset.1,hdc],by linarith only [hr.offset.1]⟩ hv hℓ hn⟩
  have hi : Irremovable p S q := fun V hV => (hj V hV).1
  have hq₁ : -v < q := by linarith only [hv'.1]
  have hq₂ : q < l := by linarith only [hl'.1]
  have hdq : -d < q := by
    apply lt_of_not_ge
    intro hle
    exact hl.clear (-q) ⟨by linarith only [hle],by linarith only [hq₁]⟩ (reverse_irremovable hi)
  have hqc : q < c := lt_of_not_ge fun hle => hr.clear q ⟨hle,hq₂⟩ hi
  right
  refine ⟨q,-d,c,hq,hd₁,hr.inside,hv',hl',hj,
    consecutive_arc ht hk he hm hd₀ hd₁ ⟨by linarith only [hl.offset.1],hdq⟩ hv hi ?_,
    consecutive_arc ht hk he hm hr.center hr.inside ⟨hqc,by linarith only [hr.offset.1]⟩ hi hℓ ?_⟩
  · exact fun z hz hi' => hz.2.ne ((hn z ⟨hz.1,hz.2.trans hq₂⟩).mp hi')
  exact fun z hz hi' => hz.1.ne' ((hn z ⟨hq₁.trans hz.1,hz.2⟩).mp hi')

end Wits.Gaussian.V14.Staircase.Central77
