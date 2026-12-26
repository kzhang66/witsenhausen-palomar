/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main91Response

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T U h f : ℝ → ℝ} {a b l r x y : ℝ}

structure SharpAdaptive91 (p : Parameters) (S T : ℝ → ℝ) (u v l r : ℝ) : Prop where
  outerLeft : u ∈ Ioo (-15.372:ℝ) (-6.15)
  innerLeft : v ∈ Ioo (-8.522:ℝ) 0
  innerRight : l ∈ Ioo (0:ℝ) 8.522
  outerRight : r ∈ Ioo (6.15:ℝ) 15.372
  leftWing : AdjacentWindow p S u v 4.2 5.843
  rightWing : AdjacentWindow p S l r 5.843 4.2
  center : CorePattern p S v l
  smooth : ∀ z ∈ Ioo u r, ¬ Irremovable p S z → Sharp91 T z


theorem forget91 {u v : ℝ} (w : SharpAdaptive91 p S T u v l r) : Adaptive p S T u v l r :=
  ⟨w.outerLeft,w.innerLeft,w.innerRight,w.outerRight,w.leftWing,w.rightWing,w.center,
    fun z hz hn => sharp_gentle91 (w.smooth z hz hn)⟩

theorem contact_wing91 (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (hp : p.σ=5) (he : S =ᵐ[p.source] T) (hm : MiddleBounds p S T (R (p.fit T))) :
    ∃ c l r b, Wing p S (R (p.fit T)) c l r ∧ (∀ x ∈ Ioo l r, Sharp91 T x) ∧ Contact T r b ∧ 10.134 < b := by
  obtain ⟨c,a,b,l,r,hc,hj,hb,hs,hd,hD,ha⟩ := hm.2.2
  refine ⟨c,l,r,b,⟨hj.pair.1,hc,?_,⟨hs.1,hj.left.2⟩,
    ⟨by linarith only [hj.right.2,hb.start.1],by linarith only [hs.2.1,hb.start.2]⟩,
    ⟨by linarith only [hb.start.1,hb.distance.1],by linarith only [hb.start.2,hb.distance.2]⟩,
    ⟨⟨hd,hD⟩,?_,fun z hz => (ha.interior z hz).2.1⟩,?_⟩,fun _ hx => sharp_arc91 ht hk ha hx,contact_of_exterior ht hk hb,
      next_center90 (E5.located ht hk hp).2.2 hb⟩
  · intro x hx hx'
    apply le_of_not_gt
    intro h
    have hh := hj.pair.2.2.2 x hx h
    exact (not_lt_of_ge ((abs_le.mp hx').2)) (hb.start.1.trans_le hh)
  · intro V hV
    exact ⟨hs.2.2.2.2 V hV,transfer_jump ht (hV.trans he) (by norm_num) (by linarith only [hb.jump])⟩
  intro z hz hi
  exact hz.2.ne (switch_unique ht hk he hj ⟨hz.1,hz.2.le.trans hj.cut.2⟩ hi)

theorem contacts91 (hk : p.k=0.2) (hp : p.σ=5) (hw : BothPackets p S h) :
    ∃ T ∈ p.canonical, S =ᵐ[p.source] T ∧ h =ᵐ[volume] p.fit T ∧
      ∃ u v l r, SharpAdaptive91 p S T u v l r ∧
        ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧
          ∃ A B, Contact U (-u) A ∧ Contact T r B ∧ 10.134 < A ∧ 10.134 < B := by
  obtain ⟨T,ht,he,hh,_,hd,_,U,hu,hflip,he',hd',_⟩ := hw
  have hm := middle_of_packet ht hk he hd.core
  obtain ⟨c,l,r,B,hr,gR,hB,hBR⟩ := contact_wing91 ht hk hp he hm
  obtain ⟨d,v,u,A,hl,gL,hA,hAL⟩ := contact_wing91 hu hk hp he' (middle_of_packet hu hk he' hd'.core)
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
  refine ⟨T,ht,he,hh,-u,-v,l,r,⟨⟨by linarith only [hl.right.2],by linarith only [hl.right.1]⟩,
    ⟨by linarith only [hl.left.2],by linarith only [hl.left.1]⟩,hr.left,hr.right,
    hL,hr.window,core_pattern ht hk he hd.core hr hl,?_⟩,U,hu,hflip,A,B,by simpa only [neg_neg] using hA,hB,hAL,hBR⟩
  intro x hx hn
  rcases lt_trichotomy x (-v) with h|eq|hlx
  · exact sharp_flip91 ht hflip gL ⟨by linarith only [h],
      by linarith only [hx.1]⟩
  · exact (hn (eq.symm ▸ hv)).elim
  rcases lt_trichotomy x l with hxl|eq|h
  · have hhx : x ∈ Ioo (-v) l := ⟨hlx,hxl⟩
    rcases core_pattern ht hk he hd.core hr hl with ⟨_,hn'⟩ | ⟨q,_,hv',hl',hj,hm'⟩
    · exact sharp_arc91 ht hk (consecutive_arc ht hk he hm hr.center hr.inside
        ⟨by linarith only [hl.offset.1,hdc],by linarith only [hr.offset.1]⟩ hv hℓ hn') hhx
    have hi : Irremovable p S q := fun V hV => (hj V hV).1
    have hq₁ : -v < q := by linarith only [hv'.1]
    have hq₂ : q < l := by linarith only [hl'.1]
    rcases lt_or_gt_of_ne (show x ≠ q from fun e => hn (e.symm ▸ hi)) with h|h
    · have hdq : -d < q := by
        apply lt_of_not_ge
        intro hle
        exact hl.clear (-q) ⟨by linarith only [hle],by linarith only [hq₁]⟩ (reverse_irremovable hi)
      exact sharp_arc91 ht hk (consecutive_arc ht hk he hm hd₀ hd₁
        ⟨by linarith only [hl.offset.1],hdq⟩ hv hi
        (fun z hz hi' => hz.2.ne ((hm' z ⟨hz.1,hz.2.trans hq₂⟩).mp hi'))) ⟨hlx,h⟩
    have hqc : q < c := lt_of_not_ge fun hle => hr.clear q ⟨hle,hq₂⟩ hi
    exact sharp_arc91 ht hk (consecutive_arc ht hk he hm hr.center hr.inside
      ⟨hqc,by linarith only [hr.offset.1]⟩ hi hℓ
      (fun z hz hi' => hz.1.ne' ((hm' z ⟨hq₁.trans hz.1,hz.2⟩).mp hi'))) ⟨h,hxl⟩
  · exact (hn (eq.symm ▸ hℓ)).elim
  exact gR _ ⟨h,hx.2⟩

end Wits.Gaussian.V14.Staircase.Central77
