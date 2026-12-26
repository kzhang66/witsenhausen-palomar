/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main77Windows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T U f : ℝ → ℝ} {x y z q : ℝ}

theorem switch_unique (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hj : Junction (R (p.fit T)) x y q)
    (hz : z ∈ Icc x y) (hi : Irremovable p S z) : z = q := by
  obtain ⟨h1,h2⟩ := extreme_choices ht z
  rw [show p.k^2=0.04 by rw [hk]; norm_num] at h1 h2
  exact (hj.unique z hz).mp ⟨_,_,(irremovable_iff ht he).mp hi,h1.1,h2.1⟩

/-- Any two distinct interior centers must be adjacent. A third would
require two gaps above 6.193 in a segment of length eight. -/
theorem between_centers (hc : MainAndOuter f T) (hx : Center f x)
    (hy : Center f y) (hx' : |x| ≤ 4) (hy' : |y| ≤ 4) (hxy : x < y) :
    ∃ r, Junction f x y r ∧ Separated f x y r := by
  obtain ⟨_,_,w,r,_,hj,_⟩ := hc.1 x hx hx'
  have hw := hj.pair.2.2.2 y hy hxy
  have hn : w = y := by
    by_contra h
    have hw' : |w| ≤ 4 := abs_le.mpr ⟨(abs_le.mp hx').1.trans hj.pair.2.2.1.le,
      hw.trans (abs_le.mp hy').2⟩
    obtain ⟨_,_,v,_,_,hj',_⟩ := hc.1 w hj.pair.2.1 hw'
    have hv := hj'.pair.2.2.2 y hy (lt_of_le_of_ne hw h)
    linarith only [(abs_le.mp hx').1,(abs_le.mp hy').2,hj.close.2.2.1,hj'.close.2.2.1,hv]
  subst w
  exact ⟨r,hj,hc.2.1 x y r hj hx' hy'⟩

structure Wing (p : Parameters) (S f : ℝ → ℝ) (c l r : ℝ) : Prop where
  center : Center f c
  inside : |c| ≤ 4
  last : ∀ x, Center f x → |x| ≤ 4 → x ≤ c
  offset : l-c ∈ Ioo (2.7:ℝ) 4
  left : l ∈ Ioo (0:ℝ) 8.522
  right : r ∈ Ioo (6.15:ℝ) 15.372
  window : AdjacentWindow p S l r 5.843 4.2
  clear : ∀ z ∈ Ico c l, ¬ Irremovable p S z

theorem wing_of_middle (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hm : MiddleBounds p S T (R (p.fit T))) :
    ∃ c l r, Wing p S (R (p.fit T)) c l r := by
  obtain ⟨c,a,b,l,r,hc,hj,hb,hs,hd,hD,ha⟩ := hm.2.2
  refine ⟨c,l,r,hj.pair.1,hc,?_,⟨hs.1,hj.left.2⟩,
    ⟨by linarith only [hj.right.2,hb.start.1],by linarith only [hs.2.1,hb.start.2]⟩,
    ⟨by linarith only [hb.start.1,hb.distance.1],by linarith only [hb.start.2,hb.distance.2]⟩,
    ⟨⟨hd,hD⟩,?_,fun z hz => (ha.interior z hz).2.1⟩,?_⟩
  · intro x hx hx'
    apply le_of_not_gt
    intro h
    have hh := hj.pair.2.2.2 x hx h
    exact (not_lt_of_ge ((abs_le.mp hx').2)) (hb.start.1.trans_le hh)
  · intro V hV
    exact ⟨hs.2.2.2.2 V hV,transfer_jump ht (hV.trans he) (by norm_num) (by linarith only [hb.jump])⟩
  intro z hz hi
  exact hz.2.ne (switch_unique ht hk he hj ⟨hz.1,hz.2.le.trans hj.cut.2⟩ hi)

theorem reverse_irremovable (hi : Irremovable p S z) :
    Irremovable p (Remote.flipLaw S) (-z) := by
  intro V hV hc
  have e : Remote.flipLaw (Remote.flipLaw S) = S := by
    funext t
    simp only [Remote.flipLaw,neg_neg]
  have he := reflected_ae hV
  rw [e] at he
  apply hi _ he
  have hn : ContinuousAt (fun t : ℝ => -t) z := continuousAt_id.neg
  exact (hc.comp hn).neg

/-- The two innermost switches enclose one complete branch, or two
complete branches separated by exactly one further genuine switch. -/
def CorePattern (p : Parameters) (S : ℝ → ℝ) (v l : ℝ) : Prop :=
  (l-v ∈ Ioo (5.4:ℝ) 8 ∧ ∀ z ∈ Ioo v l, ¬ Irremovable p S z) ∨
  ∃ q ∈ Ioo (-1.3:ℝ) 1.3, q-v ∈ Ioo (5.4:ℝ) 8 ∧ l-q ∈ Ioo (5.4:ℝ) 8 ∧
    (∀ V, V =ᵐ[p.source] S → EssentialJump V q 5.843) ∧
    ∀ z ∈ Ioo v l, Irremovable p S z ↔ z=q

theorem core_pattern {c d l r u v : ℝ} (ht : T ∈ p.canonical)
    (hk : p.k=0.2) (he : S =ᵐ[p.source] T) (hc : MainAndOuter (R (p.fit T)) T)
    (hw : Wing p S (R (p.fit T)) c l r)
    (hw' : Wing p (Remote.flipLaw S) (fun x => R (p.fit T) (-x)) d v u) :
    CorePattern p S (-v) l := by
  have hd := (center_reflected _ _).mp hw'.center
  have hd' : |-d| ≤ 4 := by simpa only [abs_neg] using hw'.inside
  have hdc := hw.last _ hd hd'
  have hz {z : ℝ} (h : z ∈ Ioo (-v) l) (hi : Irremovable p S z) :
      z ∈ Ioo (-d) c := by
    constructor
    · apply lt_of_not_ge
      intro hle
      exact hw'.clear (-z) ⟨by linarith only [hle],by linarith only [h.1]⟩
        (reverse_irremovable hi)
    exact lt_of_not_ge fun hle => hw.clear z ⟨hle,h.2⟩ hi
  rcases hdc.eq_or_lt with e|h
  · left
    refine ⟨⟨by linarith only [e,hw.offset.1,hw'.offset.1],
      by linarith only [e,hw.offset.2,hw'.offset.2]⟩,?_⟩
    intro z h hi
    have hh := hz h hi
    exact (hh.1.trans hh.2).ne e
  obtain ⟨q,hj,hs⟩ := between_centers hc hd hw.center hd' hw.inside h
  have hq := true_height ht hk he hj hs
  right
  refine ⟨q,⟨by linarith only [hq.1,(abs_le.mp hd').1],
    by linarith only [hq.2.1,(abs_le.mp hw.inside).2]⟩,
    ⟨by linarith only [hq.1,hw'.offset.1],by linarith only [hj.left.2,hw'.offset.2]⟩,
    ⟨by linarith only [hq.2.1,hw.offset.1],by linarith only [hj.right.2,hw.offset.2]⟩,
    hq.2.2.2.2,?_⟩
  intro z h
  constructor
  · intro hi
    have hh := hz h hi
    exact switch_unique ht hk he hj ⟨hh.1.le,hh.2.le⟩ hi
  rintro rfl
  exact hq.2.2.2.1


/-- On a certified interval containing [-6.15, 6.15] there are exactly
four or five irremovable jumps, with all five thresholds explicit. -/
def CentralBlock (p : Parameters) (S : ℝ → ℝ) : Prop :=
  ∃ u v l r : ℝ, u ∈ Ioo (-15.372:ℝ) (-6.15) ∧ v ∈ Ioo (-8.522:ℝ) 0 ∧
    l ∈ Ioo (0:ℝ) 8.522 ∧ r ∈ Ioo (6.15:ℝ) 15.372 ∧
    AdjacentWindow p S u v 4.2 5.843 ∧ AdjacentWindow p S l r 5.843 4.2 ∧
    CorePattern p S v l

theorem block_of_packets {h : ℝ → ℝ} (hk : p.k=0.2) (hw : BothPackets p S h) :
    CentralBlock p S := by
  obtain ⟨T,ht,he,_,_,hd,_,U,hu,hflip,he',hd',_⟩ := hw
  obtain ⟨c,l,r,hr⟩ := wing_of_middle ht hk he (middle_of_packet ht hk he hd.core)
  obtain ⟨d,v,u,hl⟩ := wing_of_middle hu hk he' (middle_of_packet hu hk he' hd'.core)
  have er : R (p.fit U) = fun x => R (p.fit T) (-x) := by
    obtain ⟨V,_,hv,hv'⟩ := Geo.reflected ht
    have ef : p.fit U = p.fit V := congrArg post (Measure.map_congr (hflip.trans hv.symm))
    rw [ef]
    exact funext hv'
  rw [er] at hl
  exact ⟨-u,-v,l,r,⟨by linarith only [hl.right.2],by linarith only [hl.right.1]⟩,
    ⟨by linarith only [hl.left.2],by linarith only [hl.left.1]⟩,hr.left,hr.right,
    reverse_window hl.window,hr.window,core_pattern ht hk he hd.core hr hl⟩


end Wits.Gaussian.V14.Staircase.Central77
