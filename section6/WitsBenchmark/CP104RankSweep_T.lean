/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP74CutWalk
public import WitsBenchmark.V14OuterRankAdvance_M

@[expose] public section

-- V14RankCells.lean

/-! E.17. The state of a real optimizer is enclosed with exact endpoints.
The output table uses multiples of 2⁻¹⁰⁰. All arithmetic in this module is
over ℝ. Rounding can enlarge the proposed interval at any subsequent test. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate Outer.Ranking
set_option maxRecDepth 45000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false
abbrev Cut := Outer.Ranking.State

structure Span where
  lo : ℝ
  hi : ℝ

def Span.has (a : Span) (x : ℝ) := x ∈ Icc a.lo a.hi
def Span.within (a b : Span) := b.lo ≤ a.lo ∧ a.hi ≤ b.hi
def Span.hits (a b : Span) := a.lo ≤ b.hi ∧ b.lo ≤ a.hi
def Span.live (a : Span) := a.lo ≤ a.hi
def Span.clip (a b : Span) : Span := ⟨max a.lo b.lo,min a.hi b.hi⟩
def Span.plus (a b : Span) : Span := ⟨a.lo+b.lo,a.hi+b.hi⟩
def Span.minus (a b : Span) : Span := ⟨a.lo-b.hi,a.hi-b.lo⟩
def Span.turn (a : Span) : Span := ⟨-a.hi,-a.lo⟩
def Span.half (a : Span) : Span := ⟨a.lo/2,a.hi/2⟩
def Span.part (a : Span) (n j : ℕ) : Span :=
  ⟨a.lo+(j:ℝ)*(a.hi-a.lo)/n,a.lo+((j:ℝ)+1)*(a.hi-a.lo)/n⟩

variable {a b : Span} {y z : ℝ} {x u v : Cut} {i m j : ℕ}

theorem Span.has.enlarge (h : a.has y) (h' : a.within b) : b.has y :=
  ⟨h'.1.trans h.1,h.2.trans h'.2⟩
theorem Span.has.meet (h : a.has y) (h' : b.has y) : a.hits b :=
  ⟨h.1.trans h'.2,h'.1.trans h.2⟩
theorem Span.has.live (h : a.has y) : a.live := h.1.trans h.2
theorem Span.has.clip (h : a.has y) (h' : b.has y) : (a.clip b).has y :=
  ⟨max_le h.1 h'.1,le_min h.2 h'.2⟩
theorem Span.has.plus (h : a.has y) (h' : b.has z) : (a.plus b).has (y+z) :=
  ⟨add_le_add h.1 h'.1,add_le_add h.2 h'.2⟩
theorem Span.has.minus (h : a.has y) (h' : b.has z) : (a.minus b).has (y-z) :=
  ⟨sub_le_sub h.1 h'.2,sub_le_sub h.2 h'.1⟩
theorem Span.has.turn (h : a.has y) : a.turn.has (-y) :=
  ⟨neg_le_neg h.2,neg_le_neg h.1⟩
theorem Span.has.half (h : a.has y) : a.half.has (y/2) :=
  ⟨div_le_div_of_nonneg_right h.1 (by norm_num),div_le_div_of_nonneg_right h.2 (by norm_num)⟩
theorem Span.has.part (h : a.has y) {n : ℕ} (hn : 0<n) :
    ∃ r : ℕ, r<n ∧ (a.part n r).has y := by
  obtain ⟨r,hr,hl,hu⟩ := offset_bin h hn
  exact ⟨r,hr,hl,hu⟩

structure Band where
  gap : Span
  off : Span
  dl : Span
  dr : Span
  left : Span
  right : Span

def Band.holds (A : Band) (x : Cut) :=
  A.gap.has x.g ∧ A.off.has x.e ∧ A.dl.has x.dl ∧ A.dr.has x.dr ∧ A.left.has x.L ∧ A.right.has x.R
def Band.live (A : Band) :=
  A.gap.live ∧ A.off.live ∧ A.dl.live ∧ A.dr.live ∧ A.left.live ∧ A.right.live
def Band.within (A B : Band) :=
  A.gap.within B.gap ∧ A.off.within B.off ∧ A.dl.within B.dl ∧ A.dr.within B.dr ∧
    A.left.within B.left ∧ A.right.within B.right
def Band.valid (A B : Band) := A.live → A.within B
def Band.reverse (A : Band) : Band := ⟨A.gap,A.off.turn,A.dr,A.dl,A.right,A.left⟩
def broad : Band := ⟨⟨4.2,12.1⟩,⟨-2.2,2.2⟩,⟨2.05,6.01⟩,⟨1.9,6.32⟩,⟨4.2,11.86⟩,⟨4.2,11.86⟩⟩
def central : Band := ⟨⟨5.843,7.572⟩,⟨-0.535,0.535⟩,⟨2.52,4.325⟩,⟨2.52,4.325⟩,⟨5.15,8.30⟩,⟨5.15,8.30⟩⟩
def initial (i : ℕ) : Band := if i<516 then central else broad

variable {A B : Band}
theorem Band.holds.live (h : A.holds x) : A.live :=
  ⟨h.1.live,h.2.1.live,h.2.2.1.live,h.2.2.2.1.live,h.2.2.2.2.1.live,h.2.2.2.2.2.live⟩
theorem Band.holds.enlarge (h : A.holds x) (he : A.valid B) : B.holds x := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := he h.live
  exact ⟨h.1.enlarge ha,h.2.1.enlarge hb,h.2.2.1.enlarge hc,h.2.2.2.1.enlarge hd,
    h.2.2.2.2.1.enlarge he,h.2.2.2.2.2.enlarge hf⟩
theorem Band.holds.reverse (h : A.holds (mirror x)) : A.reverse.holds x := by
  have hh : A.off.has (-x.e) := h.2.1
  have h' := hh.turn
  rw [neg_neg] at h'
  exact ⟨h.1,h',h.2.2.2.1,h.2.2.1,h.2.2.2.2.2,h.2.2.2.2.1⟩

def sourceCell (i : ℕ) : Span := ⟨(i:ℝ)/80,((i:ℝ)+1)/80⟩
def splitCell (i m : ℕ) : Span := ⟨(5*(i:ℝ)+m)/400,(5*(i:ℝ)+m+1)/400⟩
def gapCell (j : ℕ) : Span := ⟨(2100+(j:ℝ))/500,(2101+(j:ℝ))/500⟩

structure Mark where
  row : ℕ
  sub : ℕ
  gap : ℕ

def Mark.size (d : Mark) := d.row < 2760 ∧ d.sub < 5 ∧ d.gap < 3950
def Mark.tracks (d : Mark) (x : Cut) :=
  d.size ∧ (splitCell d.row d.sub).has x.c ∧ (gapCell d.gap).has x.g
def Mark.zone (d : Mark) (k : ℕ) := if k<19 then sourceCell d.row else splitCell d.row d.sub

variable {d : Mark}
theorem Mark.tracks.row (h : d.tracks x) : (sourceCell d.row).has x.c := by
  have hm : (d.sub:ℝ)+1 ≤ 5 := by exact_mod_cast h.1.2.1
  have hs := h.2.1
  unfold Span.has splitCell at hs
  refine ⟨?_,?_⟩ <;> dsimp [sourceCell] <;>
    linarith only [hs.1,hs.2,hm,Nat.cast_nonneg (α:=ℝ) d.sub]

theorem Mark.tracks.zone (h : d.tracks x) (k : ℕ) : (d.zone k).has x.c := by
  unfold Mark.zone
  split
  · exact h.row
  exact h.2.1

theorem Mark.tracks.initial (h : d.tracks x) (h₀ : startRange x)
    (h₁ : x.c ≤ 6.45 → central.holds x) : (Sweep.initial d.row).holds x := by
  unfold Sweep.initial
  split
  · next hi =>
      have hl : (d.row:ℝ)+1 ≤ 516 := by exact_mod_cast hi
      have hu : x.c ≤ ((d.row:ℝ)+1)/80 := h.row.2
      exact h₁ (by linarith only [hl,hu])
  exact h₀

theorem mark_exists (hc : x.c ∈ Icc (0:ℝ) 34.5) (hg : x.g ∈ Icc (4.2:ℝ) 12.1) :
    ∃ d, Mark.tracks d x := by
  obtain ⟨i,m,hi,hm,hl,hr⟩ := source_bin hc
  obtain ⟨j,hj,ha,hb⟩ := gap_bin hg
  refine ⟨⟨i,m,j⟩,⟨hi,hm,hj⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    dsimp [splitCell,gapCell] <;> linarith only [hl,hr,ha,hb]

abbrev Book := ℕ → Band
def hit (b : Book) (x : Cut) :=
  ∃ i : ℕ, i < 2760 ∧ (sourceCell i).has x.c ∧ (b i).holds x
def ReadLeft (b : Book) (c : Span) (l : Span) :=
  ∀ i : ℕ, i < 2760 →
  (c.hits (sourceCell i) → (b i).dr.within l) ∧
  (c.turn.hits (sourceCell i) → (b i).dl.within l)
def ReadRight (b : Book) (c : Span) (r : Span) :=
  (∀ i : ℕ, i < 2760 → c.hits (sourceCell i) → (b i).dl.within r) ∧
  (34.5 < c.hi → broad.dl.within r)

variable {b₀ : Book} {l r : Span}
theorem ReadLeft.sound (h : ReadLeft b₀ a l) (hc : a.has u.c)
    (he : EitherRay (hit b₀) u) : l.has u.dr := by
  rcases le_total 0 u.c with h'|h'
  · obtain ⟨i,hi,hl,hr⟩ := he.1 h'
    exact hr.2.2.2.1.enlarge ((h i hi).1 (hc.meet hl))
  obtain ⟨i,hi,hl,hr⟩ := he.2 h'
  exact hr.2.2.1.enlarge ((h i hi).2 (hc.turn.meet hl))

theorem ReadRight.sound (h : ReadRight b₀ a r) (hc : a.has v.c)
    (he : Forward (hit b₀) v) : r.has v.dl := by
  rcases he with ⟨_,_,i,hi,hl,hr⟩|⟨hz,hd⟩
  · exact hr.2.2.1.enlarge (h.1 i hi (hc.meet hl))
  exact Span.has.enlarge (a:=broad.dl) hd (h.2 (hz.trans_le hc.2))

/-- The position of a neighbor is recomputed after the first spacing intersection. -/
def Clip (A : Band) (l r : Span) : Band :=
  ⟨A.gap,A.off,A.dl,A.dr,A.left.clip (A.dl.plus l),A.right.clip (A.dr.plus r)⟩
structure Neighbors (x u v : Cut) : Prop where
  prev : u.c=x.c-x.L
  next : v.c=x.c+x.R
  left : x.L=x.dl+u.dr
  right : x.R=x.dr+v.dl

theorem spacing (hn : Neighbors x u v) (h : A.holds x) (hl : l.has u.dr) (hr : r.has v.dl) :
    (Clip A l r).holds x := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1.clip ?_,h.2.2.2.2.2.clip ?_⟩
  · rw [hn.left];exact h.2.2.1.plus hl
  rw [hn.right];exact h.2.2.2.1.plus hr

structure Query (b : Book) (c : Span) (A : Band) (l r : Span) : Prop where
  left : ReadLeft b (c.minus A.left) l
  right : ReadRight b (c.plus A.right) r

theorem Query.read (h : Query b₀ a A l r) (hn : Neighbors x u v) (hc : a.has x.c)
    (hx : A.holds x) (hu : EitherRay (hit b₀) u) (hv : Forward (hit b₀) v) :
    l.has u.dr ∧ r.has v.dl := by
  refine ⟨h.left.sound ?_ hu,h.right.sound ?_ hv⟩
  · rw [hn.prev];exact hc.minus hx.2.2.2.2.1
  rw [hn.next];exact hc.plus hx.2.2.2.2.2

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end

-- V14RankPressure.lean
/-! A pressure record is used twice. First it constrains the imbalance.
Then, on the actual offset subdivision, it must intersect the source score. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate Outer.Ranking
set_option maxRecDepth 45000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false

structure Law (x : Cut) : Prop where
  left : x.dl=x.g/2+x.e
  right : x.dr=x.g/2-x.e

theorem law (T : ℝ → ℝ) (a p q : ℝ) : Law (stats T a p q) := by
  constructor <;> simp only [stats,atCut] <;> ring

structure PairTest where
  pressure : Span
  source : Span

def PairTest.measured (C : PairTest) (x : Cut) (F : ℝ) :=
  C.pressure.has F ∧ C.source.has (F-x.dr)
def PairTest.survives (C : PairTest) (A : Band) := (A.dr.plus C.source).hits C.pressure

variable {C : PairTest} {A B : Band} {x u v : Cut} {l r g e : Span} {F : ℝ} {d : Mark}
theorem PairTest.pass (h : C.measured x F) (hx : A.holds x) : C.survives A := by
  have he := hx.2.2.2.1.plus h.2
  rw [show x.dr+(F-x.dr)=F by ring] at he
  exact he.meet h.1

def refineBand (A : Band) (l r g e : Span) :=
  Clip ⟨g,e,A.dl.clip (g.half.plus e),A.dr.clip (g.half.minus e),A.left,A.right⟩ l r

theorem refine_sound (hn : Neighbors x u v) (hx : Law x) (h : A.holds x)
    (hl : l.has u.dr) (hr : r.has v.dl) (hg : g.has x.g) (he : e.has x.e) :
    (refineBand A l r g e).holds x := by
  apply spacing hn _ hl hr
  refine ⟨hg,he,h.2.2.1.clip ?_,h.2.2.2.1.clip ?_,h.2.2.2.2.1,h.2.2.2.2.2⟩
  · rw [hx.left];exact hg.half.plus he
  rw [hx.right];exact hg.half.minus he

def tighten (A : Band) (g tie : Span) (C : PairTest) :=
  (((A.off.clip ((g.half.plus C.source).minus C.pressure)).clip (A.dl.minus g.half)).clip
    (g.half.minus A.dr)).clip tie

theorem tighten_sound (hx : Law x) (h : A.holds x) (hg : g.has x.g)
    (ht : e.has x.e) (hm : C.measured x F) : (tighten A g e C).has x.e := by
  have h₁ := (hg.half.plus hm.2).minus hm.1
  have h₂ := h.2.2.1.minus hg.half
  have h₃ := hg.half.minus h.2.2.2.1
  rw [show x.g/2+(F-x.dr)-F=x.e by linarith only [hx.right]] at h₁
  rw [show x.dl-x.g/2=x.e by linarith only [hx.left]] at h₂
  rw [show x.g/2-x.dr=x.e by linarith only [hx.right]] at h₃
  exact (((h.2.1.clip h₁).clip h₂).clip h₃).clip ht

structure Trial where
  left₀ : Span
  right₀ : Span
  left : Span
  right : Span
  first : PairTest
  tie : Span
  count : ℕ
  last : ℕ → PairTest

def Trial.trim (t : Trial) (A : Band) := Clip A t.left₀ t.right₀
def Trial.narrow (t : Trial) (A : Band) (d : Mark) :=
  let M := t.trim A
  let G := M.gap.clip (gapCell d.gap)
  refineBand M t.left t.right G (tighten M G t.tie t.first)
def Trial.subpiece (t : Trial) (A : Band) (d : Mark) (i : ℕ) :=
  let M := t.narrow A d
  refineBand M t.left t.right M.gap (M.off.part t.count i)

/-- All these tests involve only the supplied numbers, even for a rejected cell.
A final test is required on every surviving offset subpiece in rounds 12–19. -/
structure Checked (t : Trial) (b : Book) (k : ℕ) (d : Mark) (B : Band) : Prop where
  before : Query b (d.zone k) (b d.row) t.left₀ t.right₀
  after : (t.trim (b d.row)).live → Query b (d.zone k) (t.trim (b d.row)) t.left t.right
  early : k<12 → (t.narrow (b d.row) d).valid B
  count : 12 ≤ k → (t.narrow (b d.row) d).live → 0 < t.count
  late : 12 ≤ k → ∀ i : ℕ, i<t.count →
    (t.last i).survives (t.subpiece (b d.row) d i) → (t.subpiece (b d.row) d i).valid B

/-- The physical inputs are the two force enclosures and the endpoint tie.
The refined query is made only when the actual imbalance is in its subpiece. -/
structure Measured (t : Trial) (k : ℕ) (A : Band) (d : Mark) (x : Cut) (F : ℝ) : Prop where
  first : t.first.measured x F
  tie : t.tie.has x.e
  last : 12 ≤ k → ∀ i : ℕ, i<t.count →
    (t.subpiece A d i).holds x → (t.last i).measured x F

variable {t : Trial} {b : Book} {k : ℕ}
theorem Checked.transfer (h : Checked t b k d B) (hm : Measured t k (b d.row) d x F)
    (hx : (b d.row).holds x) (hd : d.tracks x) (hlaw : Law x)
    (hn : Neighbors x u v) (hu : EitherRay (hit b) u) (hv : Forward (hit b) v) : B.holds x := by
  have hz := hd.zone k
  obtain ⟨hl,hr⟩ := h.before.read hn hz hx hu hv
  have h₁ : (t.trim (b d.row)).holds x := spacing hn hx hl hr
  obtain ⟨hl',hr'⟩ := (h.after h₁.live).read hn hz h₁ hu hv
  have hg := h₁.1.clip hd.2.2
  have ht := tighten_sound hlaw h₁ hg hm.tie hm.first
  have h₂ : (t.narrow (b d.row) d).holds x := refine_sound hn hlaw h₁ hl' hr' hg ht
  rcases lt_or_ge k 12 with he|he
  · exact h₂.enlarge (h.early he)
  obtain ⟨i,hi,hp⟩ := h₂.2.1.part (h.count he h₂.live)
  have h₃ : (t.subpiece (b d.row) d i).holds x :=
    refine_sound hn hlaw h₂ hl' hr' h₂.1 hp
  exact h₃.enlarge (h.late he i hi (PairTest.pass (hm.last he i hi h₃) h₃))

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end

-- V14RankRounds.lean
/-! The same nominal source and gap cell can be followed through all twenty
rounds. At an endpoint shared by two gap cells the last projection may use
either cell. The retained row still belongs to the original table. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate Outer.Ranking
set_option maxRecDepth 45000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false

structure Project (A : Band) (r : Outer.Ranking.Entry) : Prop where
  order : r.first ≤ r.last
  low : 2100+(r.first:ℝ) ≤ 500*A.gap.lo
  high : 500*A.gap.hi ≤ 2101+(r.last:ℝ)
  e₁ : Outer.Ranking.read Den r.el ≤ 1000000*(A.off.lo+1)
  e₂ : 1000000*(A.off.hi+1) ≤ Outer.Ranking.read Den r.eh
  d₁ : Outer.Ranking.read Den r.dl ≤ 1000000*A.dr.lo
  d₂ : 1000000*A.dr.hi ≤ Outer.Ranking.read Den r.dh
  left : 1000000*A.left.hi ≤ Outer.Ranking.read Den r.lh
  r₁ : Outer.Ranking.read Den r.rl ≤ 1000000*A.right.lo
  r₂ : 1000000*A.right.hi ≤ Outer.Ranking.read Den r.rh

variable {A : Band} {r : Outer.Ranking.Entry} {x : Cut} {d : Mark}
theorem Project.apply (h : Project A r) (hr : r.index = d.row)
    (hx : d.tracks x) (ha : A.holds x) : r.covers x := by
  have hp : 0 < r.last-r.first+1 := Nat.succ_pos _
  have hl : 0 ≤ 500*x.g-(2100+(r.first:ℝ)) := by linarith only [h.low,ha.1.1]
  have hu : 500*x.g-(2100+(r.first:ℝ)) ≤ ((r.last-r.first+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_sub h.order,Nat.cast_one]
    linarith only [h.high,ha.1.2]
  obtain ⟨j,hj,h₁,h₂⟩ := bin hp hl hu
  have hc₁ : (5*(d.row:ℝ)+d.sub)/400 ≤ x.c := hx.2.1.1
  have hc₂ : x.c ≤ (5*(d.row:ℝ)+d.sub+1)/400 := hx.2.1.2
  refine final_bin d.sub (r.first+j) hx.1.2.1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hr];linarith only [hc₁]
  · rw [hr];linarith only [hc₂]
  · have := h.order
    exact ⟨by omega,by omega⟩
  · rw [Nat.cast_add];linarith only [h₁]
  · rw [Nat.cast_add];linarith only [h₂]
  · exact ⟨by linarith only [h.e₁,ha.2.1.1],by linarith only [h.e₂,ha.2.1.2]⟩
  · exact ⟨by linarith only [h.d₁,ha.2.2.2.1.1],by linarith only [h.d₂,ha.2.2.2.1.2]⟩
  · linarith only [h.left,ha.2.2.2.2.1.2]
  exact ⟨by linarith only [h.r₁,ha.2.2.2.2.2.1],by linarith only [h.r₂,ha.2.2.2.2.2.2]⟩

structure Run where
  admitted : Mark → Prop
  book : ℕ → Book
  trial : ℕ → Mark → Trial


def Run.record (s : Run) (k : ℕ) (x : Cut) :=
  ∃ d : Mark, d.tracks x ∧ s.admitted d ∧ (s.book k d.row).holds x

/-- Bounds on physical forces and the endpoint imbalance are separate from
the finite tests. They need only hold on an active incoming box. -/
def Run.physical (s : Run) :=
  ∀ T ∈ classical.canonical, ∀ a p q : ℝ, p ∈ Icc (0:ℝ) 34.5 →
    a ∈ jumps T → p ∈ jumps T → q ∈ jumps T →
    MatrixProof.Next T a p → MatrixProof.Next T p q →
    ∀ k : ℕ, k<20 → ∀ d : Mark, d.tracks (stats T a p q) → s.admitted d →
      (s.book k d.row).holds (stats T a p q) →
      Measured (s.trial k d) k (s.book k d.row) d (stats T a p q) (averageForce classical T p)

variable {s : Run} {k : ℕ}

theorem Run.visible (h : Actual (s.record k)) : Actual (hit (s.book k)) := by
  intro T ht a p q hw ha hp hq hn hm
  obtain ⟨d,hd,_,hx⟩ := h T ht a p q hw ha hp hq hn hm
  exact ⟨d.row,hd.1.1,hd.row,hx⟩






end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end
