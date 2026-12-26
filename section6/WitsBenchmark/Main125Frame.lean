/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main125Wing

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {S h : ℝ → ℝ}

theorem frame125 (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum) :
    ∃ T ∈ classical.canonical, S =ᵐ[classical.source] T ∧ h =ᵐ[volume] classical.fit T ∧
      ∃ u v l r, SharpAdaptive91 classical S T u v l r ∧
        ∃ U ∈ classical.canonical, U =ᵐ[classical.source] Remote.flipLaw T ∧
          ∃ A B, Contact U (-u) A ∧ Contact T r B ∧ 10.134 < A ∧ 10.134 < B ∧
            Front125 U (-v) (-u) A ∧ Front125 T l r B := by
  have hk : classical.k=0.2 := by norm_num [classical]
  have hp : classical.σ=5 := by norm_num [classical]
  obtain ⟨T,ht,he,hh,_,hd,_,U,hu,hflip,he',_,_⟩ := (every_optimal_central ha ho hk hp).1
  have hm := middle_of_packet ht hk he hd.core
  obtain ⟨c,l,r,B,hr,gR,hB,hBR,fR⟩ := one_wing125 ht he
  obtain ⟨d,v,u,A,hl,gL,hA,hAL,fL⟩ := one_wing125 hu he'
  have er : R (classical.fit U) = fun x => R (classical.fit T) (-x) := by
    obtain ⟨V,_,hv,hv'⟩ := Geo.reflected ht
    have ef : classical.fit U = classical.fit V := congrArg post (Measure.map_congr (hflip.trans hv.symm))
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
    hL,hr.window,core_pattern ht hk he hd.core hr hl,?_⟩,U,hu,hflip,A,B,by simpa only [neg_neg] using hA,hB,hAL,hBR,by simpa only [neg_neg] using fL,fR⟩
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
    have hi : Irremovable classical S q := fun V hV => (hj V hV).1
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

theorem frame_heights125 {T U : ℝ → ℝ} {u v A : ℝ}
    (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (hf : U =ᵐ[classical.source] Remote.flipLaw T) (f : Front125 U (-v) (-u) A) :
    T v - leftSignal T v ∈ Ioo (5.932:ℝ) 7.222 := by
  have h := f.2
  rw [← reflect_height ht hu hf (-v),neg_neg] at h
  exact h

end Wits.Gaussian.V14.Staircase.Central77
