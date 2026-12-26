/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main81Secants
public import WitsBenchmark.Main80Entry_T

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

/-- Simultaneous geometry and smoothness all the way to the two actual
outer bounding switches. All branch traces use one representative. -/
structure Adaptive (p : Parameters) (S T : ℝ → ℝ) (u v l r : ℝ) : Prop where
  outerLeft : u ∈ Ioo (-15.372:ℝ) (-6.15)
  innerLeft : v ∈ Ioo (-8.522:ℝ) 0
  innerRight : l ∈ Ioo (0:ℝ) 8.522
  outerRight : r ∈ Ioo (6.15:ℝ) 15.372
  leftWing : AdjacentWindow p S u v 4.2 5.843
  rightWing : AdjacentWindow p S l r 5.843 4.2
  center : CorePattern p S v l
  smooth : ∀ z ∈ Ioo u r, ¬ Irremovable p S z → Gentle T z

theorem adaptive_of_packets (hk : p.k=0.2) (hw : BothPackets p S h) :
    ∃ T ∈ p.canonical, S =ᵐ[p.source] T ∧ h =ᵐ[volume] p.fit T ∧
      ∃ u v l r, Adaptive p S T u v l r := by
  obtain ⟨T,ht,he,hh,_,hd,_,U,hu,hflip,he',hd',_⟩ := hw
  have hm := middle_of_packet ht hk he hd.core
  obtain ⟨c,l,r,hr,gR⟩ := gentle_wing ht hk he hm
  obtain ⟨d,v,u,hl,gL⟩ := gentle_wing hu hk he' (middle_of_packet hu hk he' hd'.core)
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
  refine ⟨T,ht,he,hh,-u,-v,l,r,⟨by linarith only [hl.right.2],by linarith only [hl.right.1]⟩,
    ⟨by linarith only [hl.left.2],by linarith only [hl.left.1]⟩,hr.left,hr.right,
    hL,hr.window,core_pattern ht hk he hd.core hr hl,?_⟩
  intro x hx hn
  rcases lt_trichotomy x (-v) with h|eq|hlx
  · exact gentle_flip ht hflip gL ⟨by linarith only [h],
      by linarith only [hx.1]⟩
  · exact (hn (eq.symm ▸ hv)).elim
  rcases lt_trichotomy x l with hxl|eq|h
  · have hhx : x ∈ Ioo (-v) l := ⟨hlx,hxl⟩
    rcases core_pattern ht hk he hd.core hr hl with ⟨_,hn'⟩ | ⟨q,_,hv',hl',hj,hm'⟩
    · exact gentle_arc (consecutive_arc ht hk he hm hr.center hr.inside
        ⟨by linarith only [hl.offset.1,hdc],by linarith only [hr.offset.1]⟩ hv hℓ hn') hhx
    have hi : Irremovable p S q := fun V hV => (hj V hV).1
    have hq₁ : -v < q := by linarith only [hv'.1]
    have hq₂ : q < l := by linarith only [hl'.1]
    rcases lt_or_gt_of_ne (show x ≠ q from fun e => hn (e.symm ▸ hi)) with h|h
    · have hdq : -d < q := by
        apply lt_of_not_ge
        intro hle
        exact hl.clear (-q) ⟨by linarith only [hle],by linarith only [hq₁]⟩ (reverse_irremovable hi)
      exact gentle_arc (consecutive_arc ht hk he hm hd₀ hd₁
        ⟨by linarith only [hl.offset.1],hdq⟩ hv hi
        (fun z hz hi' => hz.2.ne ((hm' z ⟨hz.1,hz.2.trans hq₂⟩).mp hi'))) ⟨hlx,h⟩
    have hqc : q < c := lt_of_not_ge fun hle => hr.clear q ⟨hle,hq₂⟩ hi
    exact gentle_arc (consecutive_arc ht hk he hm hr.center hr.inside
      ⟨hqc,by linarith only [hr.offset.1]⟩ hi hℓ
      (fun z hz hi' => hz.1.ne' ((hm' z ⟨hq₁.trans hz.1,hz.2⟩).mp hi'))) ⟨h,hxl⟩
  · exact (hn (eq.symm ▸ hℓ)).elim
  exact gR _ ⟨h,hx.2⟩

end Wits.Gaussian.V14.Staircase.Central77
