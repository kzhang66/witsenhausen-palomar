/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Main152Aperture_T
public import WitsBenchmark.Main93Facets
public import WitsBenchmark.V14OuterExcess

@[expose] public section

-- Bodies of two modules on the terms and the sheet of the rank fee, with the imports replaced
-- by their counterparts in this project.

/-! Source distance, source variance and mass-ratio endpoints for the
four directional half-risks. The reflected side uses the actual mass,
without assuming an odd encoder. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Outer (interval_mass_pos) -- the only change to the copied text
set_option maxRecDepth 45000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false
variable {C L A B D : Span} {W : Band} {a p q b y : ℝ} {w : Debit}

def endMean (p l : ℝ) := p-meanX classical (p-l) p

def debitData (C L : Span) (w : Debit) :=
  0 < L.lo ∧ 0 ≤ w.distance.lo ∧
  w.distance.lo ≤ endMean C.lo L.lo ∧ endMean C.hi L.hi ≤ w.distance.hi ∧
  maxVar C.lo C.hi L.hi ≤ w.variance

theorem left_debit (h : debitData C L w) (hp : C.has p) (hl : L.has (p-a)) :
    0 ≤ w.distance.lo ∧ w.distance.has |p-meanX classical a p| ∧
    Outer.Debit.Source.variance classical a p ≤ w.variance := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  have h₅ : a < p := by linarith only [hl.1,h₀]
  have h₆ := (h₀.trans_le hl.1).trans_le hl.2
  have h₇ := mean_moves (p:=classical) rfl (sub_lt_self C.lo h₀) h₅ hp.1
    (by linarith only [hl.1])
  have h₈ := mean_moves (p:=classical) rfl h₅ (sub_lt_self C.hi h₆) hp.2
    (by linarith only [hl.2])
  rw [abs_of_pos (sub_pos.mpr (mean_inside (p:=classical) rfl h₅).2)]
  exact ⟨h₁,⟨h₂.trans h₇,h₈.trans h₃⟩,(source_variance_box hp hl h₀).2.trans h₄⟩

theorem right_debit (h : debitData C.turn L w) (hp : C.has p) (hl : L.has (q-p)) :
    0 ≤ w.distance.lo ∧ w.distance.has |p-meanX classical p q| ∧
    Outer.Debit.Source.variance classical p q ≤ w.variance := by
  have h₀ : p < q := by linarith only [hl.1,h.1]
  have h₁ : L.has (-p- -q) := by rwa [neg_sub_neg]
  have h₂ := left_debit h hp.turn h₁
  rw [reverse_id (p:=classical) rfl h₀,neg_sub_neg,abs_sub_comm,mirror_variance (p:=classical) rfl h₀] at h₂
  exact h₂

/-- A cross-multiplied enclosure of a ratio of nonnegative masses. -/
def QuotientTest (A B D : Span) :=
  0 ≤ D.lo ∧ D.lo*B.hi ≤ A.lo ∧ A.hi ≤ D.hi*B.lo

theorem QuotientTest.paid (h : QuotientTest A B D) (ha : A.has y) (hb : B.has b)
    (hp : 0 < b) (hd : D.live) : D.has (y/b) :=
  ⟨(le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left hb.2 h.1).trans (h.2.1.trans ha.1)),
    (div_le_iff₀ hp).mpr (ha.2.trans (h.2.2.trans (mul_le_mul_of_nonneg_left hb.1 (h.1.trans hd))))⟩

def behind (C L : Span) : Span :=
  ⟨priorRatio (C.lo-L.lo) C.lo,priorRatio (C.hi-L.hi) C.hi⟩

def ahead (C L : Span) : Span := (Span.mk 1 1).minus (nextFrac C L)

def oddsTest (C : Span) (W : Band) (D : Span) (turn : Bool) :=
  0 ≤ W.left.lo ∧ 0 ≤ W.right.lo ∧ D.live ∧
  if turn then QuotientTest (behind C W.left) (ahead C W.right) D
  else QuotientTest (ahead C W.right) (behind C W.left) D

theorem weight_tail (h : a < p) : weight a p = Q₀ a-Q₀ p := by
  have hs := measureReal_union (μ:=classical.source)
    (show Disjoint (Ioc a p) (Ioi p) from Ioc_disjoint_Ioi_same) measurableSet_Ioi
  rw [Ioc_union_Ioi_eq_Ioi h.le] at hs
  exact eq_sub_of_add_eq hs.symm

theorem mass_spans (hp : C.has p) (hl : L.has (p-a)) (hr : B.has (q-p))
    (hl₀ : 0 ≤ L.lo) (hr₀ : 0 ≤ B.lo) (ha : a < p) (hq : p < q) :
    (behind C L).has (weight a p/Q₀ p) ∧ (ahead C B).has (weight p q/Q₀ p) := by
  rw [weight_tail ha,weight_tail hq,sub_div (Q₀ p),div_self (Geo.tpos classical p).ne']
  exact ⟨prior_box hp hl hl₀,Span.has.minus (a:=⟨1,1⟩) ⟨le_rfl,le_rfl⟩ (next_box hp hr hr₀)⟩

theorem mass_forward (h : oddsTest C W D false) (hp : C.has p)
    (hl : W.left.has (p-a)) (hr : W.right.has (q-p)) (ha : a < p) (hq : p < q) :
    0 ≤ D.lo ∧ D.has (weight p q/weight a p) := by
  obtain ⟨hl₀,hr₀,hd,ht⟩ := h
  change QuotientTest (ahead C W.right) (behind C W.left) D at ht
  obtain ⟨h₁,h₂⟩ := mass_spans hp hl hr hl₀ hr₀ ha hq
  have h₃ := ht.paid h₂ h₁ (div_pos (interval_mass_pos classical ha) (Geo.tpos _ _)) hd
  rw [div_div_div_cancel_right₀ (Geo.tpos classical p).ne'] at h₃
  exact ⟨ht.1,h₃⟩

theorem mass_reverse (h : oddsTest C W D true) (hp : C.has p)
    (hl : W.left.has (p-a)) (hr : W.right.has (q-p)) (ha : a < p) (hq : p < q) :
    0 ≤ D.lo ∧ D.has (weight a p/weight p q) := by
  obtain ⟨hl₀,hr₀,hd,ht⟩ := h
  change QuotientTest (behind C W.left) (ahead C W.right) D at ht
  obtain ⟨h₁,h₂⟩ := mass_spans hp hl hr hl₀ hr₀ ha hq
  have h₃ := ht.paid h₁ h₂ (div_pos (interval_mass_pos classical hq) (Geo.tpos _ _)) hd
  rw [div_div_div_cancel_right₀ (Geo.tpos classical p).ne'] at h₃
  exact ⟨ht.1,h₃⟩

def absentTest (C L : Span) (b : ℝ) :=
  0 ≤ L.lo ∧ 0 ≤ b ∧ (nextFrac C L).hi ≤ b*(1-(nextFrac C L).hi)

theorem mass_absent (h : absentTest C L b) (hp : C.has p) (hl : L.has (q-p)) (hq : p < q) :
    Q₀ q / weight p q ≤ b := by
  have h₁ : Q₀ q/Q₀ p ≤ (nextFrac C L).hi := (next_box hp hl h.1).2
  have h₂ := h₁.trans (h.2.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left h₁ _) h.2.1))
  rw [show 1-Q₀ q/Q₀ p=weight p q/Q₀ p by
    rw [weight_tail hq,sub_div,div_self (Geo.tpos classical p).ne']] at h₂
  rw [←mul_div_assoc,div_le_div_iff_of_pos_right (Geo.tpos classical p)] at h₂
  exact (div_le_iff₀ (interval_mass_pos classical hq)).mpr h₂

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end

/-! A fee certificate uses only earlier books and finitely many checks
of source endpoints and observation strips. All directional risks below
are reconstructed from the policy and its neighboring cuts. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 45000
set_option maxHeartbeats 21000000
set_option Elab.async false
set_option autoImplicit false
variable {C L A B D : Span} {W V : Band} {G : Book} {a p q b y m : ℝ}
    {w u : Debit} {T : ℝ → ℝ} {x : Cut} {s : Run}

def ReadBack (G : Book) (C : Span) (V : Band) :=
  ReadBand G C V ∧ ReadBand G C.turn V.reverse

theorem ReadBack.sound (h : ReadBack G C V) (hc : C.has x.c)
    (hu : EitherRay (hit G) x) : V.holds x := by
  rcases le_total 0 x.c with hi|hi
  · exact h.1.sound hc (hu.1 hi)
  have ht := (h.2.sound (x:=mirror x) hc.turn (hu.2 hi)).reverse
  simpa only [Band.reverse,Span.turn,neg_neg] using ht

def feeBeam (C : Span) (W : Band) (direct : Bool) (A : Span) :=
  ∃ D : Span, oddsTest C W D (!direct) ∧ 4.2 ≤ W.gap.lo ∧ (faceCharge W.gap D).within A

theorem beam_toward {Φ : Measure ℝ} (h : feeBeam C W true A) (hc : C.has p)
    (hl : W.left.has (p-a)) (hr : W.right.has (q-p)) (ha : a < p) (hq : p < q)
    (hg : W.gap.has y) (hf : facingPacket Φ y (weight p q/weight a p)) :
    A.has (halfPaid Φ) := by
  obtain ⟨d,h₁,h₂,h₃⟩ := h
  obtain ⟨h₄,h₅⟩ := mass_forward h₁ hc hl hr ha hq
  exact (face_paid hf hg h₂ h₅ h₄).enlarge h₃

theorem beam_return {Φ : Measure ℝ} (h : feeBeam C W false A) (hc : C.has p)
    (hl : W.left.has (p-a)) (hr : W.right.has (q-p)) (ha : a < p) (hq : p < q)
    (hg : W.gap.has y) (hf : facingPacket Φ y (weight a p/weight p q)) :
    A.has (halfPaid Φ) := by
  obtain ⟨d,h₁,h₂,h₃⟩ := h
  obtain ⟨h₄,h₅⟩ := mass_reverse h₁ hc hl hr ha hq
  exact (face_paid hf hg h₂ h₅ h₄).enlarge h₃

def beyondBeam (G : Book) (C : Span) (W : Band) (A : Span) :=
  (∃ b : ℝ, absentTest C W.right b ∧ (outerCharge b).within A) ∨
  (C.hi ≤ 21 ∧ ∃ V : Band, ReadBand G (C.plus W.right) V ∧ feeBeam (C.plus W.right) V true A)

structure Card (G : Book) (C : Span) (W : Band) (w u : Debit) : Prop where
  middle₁ : feeBeam C W true w.direct
  middle₂ : feeBeam C W false u.reflected
  west : ∃ V : Band, ReadBack G (C.minus W.left) V ∧ feeBeam (C.minus W.left) V false w.reflected
  east : beyondBeam G C W u.direct
  left : debitData C W.left w
  right : debitData C.turn W.right u

theorem Card.paid (h : Card G C W w u)
    (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5) (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hs : Actual (hit G)) (hz : C.has p) (hb : W.holds (stats T a p q)) :
    w.test T a p p ∧ u.test T p q p := by
  obtain ⟨_,hu,_,_,_,hv,_⟩ := hs.neighbors ht ho hc he hw ha hp hq hn hm
  obtain ⟨w₀,u₀⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have hl : W.left.has (p-a) := hb.2.2.2.2.1
  have hr : W.right.has (q-p) := hb.2.2.2.2.2
  have hga : W.gap.has (μ T p q - μ T a p) := hb.1
  obtain ⟨h₁,h₂,h₃⟩ := twin_packets ht ho hc he hw ha hp hq hn hm
  obtain ⟨hl₁,hl₂,hl₃⟩ := left_debit h.left hz hl
  obtain ⟨hr₁,hr₂,hr₃⟩ := right_debit h.right hz hr
  refine ⟨⟨hl₁,hl₂,hl₃,?_,beam_toward h.middle₁ hz hl hr hn.1 hm.1 hga h₁⟩,
    hr₁,hr₂,hr₃,beam_return h.middle₂ hz hl hr hn.1 hm.1 hga h₂,?_⟩
  · obtain ⟨hm₁,hm₂⟩ := leftN_spec ht a
    obtain ⟨V,hv₁,hv₂⟩ := h.west
    have h₄ : (C.minus W.left).has a := by
      have h₅ := hz.minus hl
      rwa [show p-(p-a)=a by ring] at h₅
    have hv₃ := hv₁.sound h₄ hu
    have h₅ : a ∈ Icc (-34.5:ℝ) 34.5 := ⟨by linarith only [hw.1,w₀.width],hn.1.le.trans hw.2⟩
    have h₆ := previous_packet ht ho hc he h₅ hm₁ ha hp hm₂ hn
    exact beam_return hv₂ h₄ hv₃.2.2.2.2.1 hv₃.2.2.2.2.2 hm₂.1 hn.1 hv₃.1 h₆
  rcases h.east with ⟨b,hb₁,hb₂⟩|⟨hc₁,V,hv₁,hv₂⟩
  · exact (outer_paid h₃ (mass_absent hb₁ hz hr hm.1)).enlarge hb₂
  obtain ⟨hn₁,hn₂⟩ := rightN_spec ht q
  have h₄ : (C.plus W.right).has q := by
    have h₅ := hz.plus hr
    rwa [show p+(q-p)=q by ring] at h₅
  have h₅ := hz.2.trans hc₁
  have hv₃ := hv₁.sound h₄ (hv h₅).1
  have h₆ : q ∈ Icc (0:ℝ) 34.5 := ⟨hw.1.trans hm.1.le,by linarith only [h₅,u₀.width]⟩
  have h₇ := (twin_packets ht ho hc he h₆ hp hq hn₁ hm hn₂).1
  exact beam_toward hv₂ h₄ hv₃.2.2.2.2.1 hv₃.2.2.2.2.2 hm.1 hn₂.1 hv₃.1 h₇

def Run.cards (s : Run) :=
  ∀ k : ℕ, k<20 → ∀ d : Mark, d.size → s.admitted d →
    let G := s.book k
    let t := s.trial k d
    let W := t.entrance (G d.row) d
    W.live → W.off.within t.tie ∨ ∃ w u, Card G (d.zone k) W w u ∧ IntervalScale W.gap t.tie (score w u)

theorem Run.fees_of_cards (h : s.cards) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) : s.fees := by
  intro T ht a p q hw ha hp hq hn hm k hk hs d hx hd hh
  rcases h k hk d hx.1 hd hh.live with he₁|⟨w,u,hw₁,hu₁⟩
  · exact Or.inl he₁
  apply Or.inr
  exact ⟨w,u,(hw₁.paid ht ho hc he hw ha hp hq hn hm hs (hx.zone k) hh).1,
    (hw₁.paid ht ho hc he hw ha hp hq hn hm hs (hx.zone k) hh).2,hu₁⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end

