/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main95Anchor

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
open Geo.OuterTrial.FineGate Saving.Near
set_option maxHeartbeats 6500000
set_option maxRecDepth 42000
set_option autoImplicit false
set_option Elab.async false
variable {S T f h : ℝ → ℝ} {a b c d q r x l : ℝ}

theorem split_cuts95 (S : ℝ → ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    CutSet classical S a c = CutSet classical S a b ∪ CutSet classical S b c := by
  ext z
  change (z ∈ Icc a c ∧ Irremovable classical S z) ↔
    (z ∈ Icc a b ∧ Irremovable classical S z) ∨ (z ∈ Icc b c ∧ Irremovable classical S z)
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    rcases le_total z b with hz|hz
    · exact Or.inl ⟨⟨u,hz⟩,h⟩
    · exact Or.inr ⟨⟨hz,v⟩,h⟩
  · rintro (⟨⟨u,v⟩,h⟩|⟨⟨u,v⟩,h⟩)
    · exact ⟨⟨u,v.trans hbc⟩,h⟩
    · exact ⟨⟨hab.trans u,v⟩,h⟩

theorem single_cut95 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T)
    (huniq : ∀ y ∈ Icc a b, Tie (R (classical.fit T)) y ↔ y=r)
    (hr : r ∈ Icc a b) (hj : leftSignal T r < T r) :
    CutSet classical S a b = {r} := by
  ext z
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz,hi⟩
    obtain ⟨hl,hu⟩ := extreme_choices ht z
    rw [show classical.k^2=0.04 by norm_num [classical]] at hl hu
    exact (huniq z hz).mp ⟨_,_,(irremovable_iff ht he).mp hi,hl.1,hu.1⟩
  · rintro rfl
    exact ⟨hr,(irremovable_iff ht he).mpr hj⟩

theorem step_cuts95 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T)
    (hs : Step T (R (classical.fit T)) a q b) :
    CutSet classical S a b = {a+q} ∧
    ∀ V, V =ᵐ[classical.source] S → EssentialJump V (a+q) 4.2 := by
  have hq := (limits b).1.trans hs.incoming.length.1
  refine ⟨single_cut95 ht he hs.unique ⟨by linarith only [hs.advance.1],
    by linarith only [hq]⟩ (by linarith only [hs.incoming.jump]),?_⟩
  exact fun _ hv => transfer_jump ht (hv.trans he) (by norm_num) hs.incoming.jump

theorem two_cuts95 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T)
    (hj : Junction (R (classical.fit T)) x a l)
    (e : Geo.Exterior (R (classical.fit T)) T a b r)
    (hs : Separated (R (classical.fit T)) x a l) :
    CutSet classical S x b = {l,r} ∧
    ∀ V, V =ᵐ[classical.source] S → EssentialJump V l 5.843 ∧ EssentialJump V r 4.2 := by
  have w := true_height ht (by norm_num [classical]) he hj hs
  have h₁ := single_cut95 ht he hj.unique hj.cut (by linarith only [w.2.2.1])
  have h₂ := single_cut95 ht he e.unique
    ⟨by linarith only [e.distance.1],by linarith only [e.distance.2,e.spacing.1]⟩
    (by linarith only [e.jump])
  refine ⟨?_,fun V hv => ⟨w.2.2.2.2 V hv,transfer_jump ht (hv.trans he) (by norm_num) (by linarith only [e.jump])⟩⟩
  rw [split_cuts95 S hj.pair.2.2.1.le e.incoming.next.2.2.1.le,h₁,h₂]
  ext z
  simp [or_comm]

/-- The closed interval starts at the last central center and ends at the
    first fixed point following the exterior switch. -/
theorem exact_pair95 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T) :
    ∃ x a b l r : ℝ, |x| ≤ 4 ∧ Anchor95 T (R (classical.fit T)) a b r ∧
      b ∈ Ioo (10.134:ℝ) 19.522 ∧ l ∈ Ioo (0:ℝ) 8 ∧
      r ∈ Ioo (6.15:ℝ) 15.372 ∧ r-l ∈ Ioo (4.85:ℝ) 8.15 ∧
      CutSet classical S x b = {l,r} ∧
      ∀ V, V =ᵐ[classical.source] S → EssentialJump V l 5.843 ∧ EssentialJump V r 4.2 := by
  obtain ⟨x,a,b,_,l,r,hx,hj,e,_,_,hs⟩ := (canonical_main T ht).2.2
  have hb := next_center90 (E5.located ht (by norm_num [classical]) (by norm_num [classical])).2.2 e
  refine ⟨x,a,b,l,r,hx,anchor95_of_junction hx hj e,
    ⟨hb,by linarith only [e.start.2,e.spacing.2]⟩,
    ⟨by linarith only [hj.right.2,e.start.1],by linarith only [hj.left.2,(abs_le.mp hx).2]⟩,
    ⟨by linarith only [e.start.1,e.distance.1],by linarith only [e.start.2,e.distance.2]⟩,
    ⟨by linarith only [hs.2.2,e.distance.1],by linarith only [hj.right.2,e.distance.2]⟩,
    two_cuts95 ht he hj e hs⟩

end Wits.Gaussian.V14.Staircase.Central77

end


open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
open Geo.OuterTrial.FineGate Saving.Near
set_option maxHeartbeats 7500000
set_option maxRecDepth 40000
set_option autoImplicit false
set_option Elab.async false
variable {S T U f h : ℝ → ℝ} {a b c d q r x l : ℝ}

def FourSites95 (S : ℝ → ℝ) : Prop :=
  ∃ x d l r s t : ℝ, |x| ≤ 4 ∧ 0 < l ∧ l < r ∧ r < s ∧ s < t ∧ t < d ∧
    l < 8 ∧ r < 15.372 ∧ s < 25.272 ∧ t < 36.672 ∧
    r-l ∈ Ioo (5.15:ℝ) 8.15 ∧ s-r ∈ Ioo (4.2:ℝ) 10.53 ∧
    t-s ∈ Ioo (4.2:ℝ) 11.40 ∧ CutSet classical S x d = {l,r,s,t} ∧
    ∀ V, V =ᵐ[classical.source] S →
      EssentialJump V l 5.843 ∧ EssentialJump V r 5.075 ∧
      EssentialJump V s 4.2 ∧ EssentialJump V t 4.2

theorem step_spacing95 (hi : IncomingData T f l a) (hs : Step T f a q b) :
    4.2 < a+q-l ∧ a+q-l < maxLength a + 5.75 ∧ b < a + 5.75 + maxLength b := by
  have lo := (limits a).1.trans hi.length.1
  exact ⟨by linarith only [lo,hs.advance.1],
    by linarith only [hi.length.2,hs.advance.2],
    by linarith only [hs.incoming.length.2,hs.advance.2]⟩

/-- An exact count on the closed interval bounded by two realized centers.
    The inequality for the third center uses both its length regimes. -/
theorem four_sites95 (ht : T ∈ classical.canonical) (he : S =ᵐ[classical.source] T)
    (hp : Passage classical T) : FourSites95 S := by
  obtain ⟨x,a,b,l,r,hx,hj,e,_,hsep,hen,hb,hi,⟨_,_,v,H,hv⟩,_⟩ := hp
  have hb' : b < 19.522 := by linarith only [e.start.2,e.spacing.2]
  obtain ⟨q,c,u⟩ := each_center H hi.center le_rfl (lt_trans (by linarith only [hb']) hv)
  obtain ⟨lo,up,g⟩ := step_spacing95 hi u
  have hc : c ≤ 34 := by linarith only [g,(limits c).2.1,hb']
  have hw : maxLength c ≤ 5.65 := (limits_monotone hc).trans (by norm_num [maxLength])
  have hc' : c < 30.922 := by linarith only [g,hb',hw]
  obtain ⟨w,d,z⟩ := each_center H u.incoming.center u.next.2.2.1.le
    (lt_trans (by linarith only [hc']) hv)
  obtain ⟨lo',up',_⟩ := step_spacing95 u.incoming z
  have hw' : maxLength b ≤ 4.78 :=
    (limits_monotone (by linarith only [hb'] : b ≤ 20)).trans (by norm_num [maxLength])
  have lpos : 0 < l := by linarith only [hj.right.2,e.start.1]
  have hlr : 5.15 < r-l := by linarith only [hsep.2.2,hen.1.1]
  obtain ⟨ab,J⟩ := two_cuts95 ht he hj e hsep
  obtain ⟨bc,K⟩ := step_cuts95 ht he u
  obtain ⟨cd,L⟩ := step_cuts95 ht he z
  have hr : 0 < b+q-r := by linarith only [lo]
  have hxt : x ≤ b := (hj.pair.2.2.1.trans e.incoming.next.2.2.1).le
  refine ⟨x,d,l,r,b+q,c+w,hx,lpos,by linarith only [hlr],sub_pos.mp hr,
    by linarith only [lo'],by linarith only [z.incoming.length.1,(limits d).1],
    by linarith only [(abs_le.mp hx).2,hj.left.2],by linarith only [e.start.2,e.distance.2],
    by linarith only [hb',u.advance.2],by linarith only [hc',z.advance.2],
    ⟨hlr,by linarith only [hj.right.2,e.distance.2]⟩,
    ⟨lo,by linarith only [up,hw']⟩,⟨lo',by linarith only [up',hw]⟩,?_,?_⟩
  · rw [split_cuts95 S (hxt.trans u.next.2.2.1.le) z.next.2.2.1.le,
      split_cuts95 S hxt u.next.2.2.1.le,ab,bc,cd]
    ext y
    simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,or_assoc]
  · exact fun V hV => ⟨(J V hV).1,transfer_jump ht (hV.trans he) (by norm_num) hen.2.2.1,
      K V hV,L V hV⟩

theorem both_four_sites95 (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum)
    (hp : ∀ V ∈ classical.canonical, Passage classical V) :
    FourSites95 S ∧ FourSites95 (Remote.flipLaw S) := by
  obtain ⟨T,ht,he,_,_,_,_,U,hu,_,he',_,_⟩ :=
    (every_optimal_central ha ho (by norm_num [classical]) (by norm_num [classical])).1
  exact ⟨four_sites95 ht he (hp _ ht),four_sites95 hu he' (hp _ hu)⟩

end Wits.Gaussian.V14.Staircase.Central77
