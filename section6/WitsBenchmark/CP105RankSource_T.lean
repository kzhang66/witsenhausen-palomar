/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP104RankSweep_T
public import WitsBenchmark.V14GeoWeights

@[expose] public section

-- V14RankSource.lean

/-! E.17. Exact monotone bounds on the source force after one, two or
three surviving cuts. The extension beyond the table is used only for dl. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate Outer.Ranking
set_option maxRecDepth 45000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

variable {a b c u v y z F : ℝ} {A B C D E : Span} {x m n : Cut} {V W : Band} {G : Book}

def Span.prod (a b : Span) : Span :=
  ⟨min (a.lo*b.lo) (a.hi*b.lo),max (a.lo*b.hi) (a.hi*b.hi)⟩

theorem Span.has.prod (hu : A.has u) (hv : B.has v) (hp : 0 ≤ u) : (A.prod B).has (u*v) := by
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hv.1 hp)
    rcases le_total 0 B.lo with hl|hl
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_right hu.1 hl)
    exact min_le_of_right_le (mul_le_mul_of_nonpos_right hu.2 hl)
  refine le_trans (mul_le_mul_of_nonneg_left hv.2 hp) ?_
  rcases le_total 0 B.hi with hl|hl
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_right hu.2 hl)
  exact le_max_of_le_left (mul_le_mul_of_nonpos_right hu.1 hl)

def nextFrac (a b : Span) : Span :=
  ⟨ratioQ a.hi (a.hi+b.hi),ratioQ a.lo (a.lo+b.lo)⟩
def decay (a : Span) : Span := ⟨τ a.hi,τ a.lo⟩

theorem probability_down (hx : a ≤ c) (hh : 0 ≤ u) (hl : u ≤ v) :
    ratioQ c (c+v) ≤ ratioQ a (a+u) := by
  have hm : Geo.tail classical (c+v) ≤ Geo.tail classical (c+u) :=
    measureReal_mono (Ioi_subset_Ioi (by linarith only [hl]))
  exact (div_le_div_of_nonneg_right hm (Geo.tpos _ _).le).trans
    (Geo.excess_order (p:=classical) rfl hx hh)

theorem next_bound (ha : A.has a) (hb : B.has b) (hl : 0 ≤ B.lo) :
    (nextFrac A B).has (ratioQ a (a+b)) :=
  ⟨probability_down ha.2 (hl.trans hb.1) hb.2,probability_down ha.1 hl hb.1⟩

theorem decay_bound (ha : A.has a) : (decay A).has (τ a) :=
  ⟨excess_mono (p:=classical) rfl ha.2,excess_mono (p:=classical) rfl ha.1⟩

def forwardQ (x : Cut) := ratioQ x.c (x.c+x.R)

theorem forwardQ_pos (x : Cut) : 0 ≤ forwardQ x :=
  (div_pos (Geo.tpos classical _) (Geo.tpos classical _)).le

def shortEnd : Span := ⟨1.9,14.6⟩
def longEnd : Span := ⟨3.9,21⟩

/-- Projections needed to evaluate the three nested powers of the survival
ratio. There is no assumption on the sign of the proposed result. -/
structure Future (G : Book) (x m n : Cut) (F : ℝ) : Prop where
  next : m.c=x.c+x.R
  second : n.c=m.c+m.R
  front : Forward (hit G) m
  near : x.c ≤ 21 → hit G m ∧ Forward (hit G) n
  core : x.c ≤ 10 → hit G n
  one : 8.4 ≤ m.c → ∃ K, shortEnd.has K ∧ F-x.dr+τ x.c=forwardQ x*(m.dl+K)
  two : x.c ≤ 21 → ∃ K, shortEnd.has K ∧
    F-x.dr+τ x.c=forwardQ x*(m.g+forwardQ m*(n.dl+K))
  three : x.c ≤ 10 → ∃ K, longEnd.has K ∧
    F-x.dr+τ x.c=forwardQ x*(m.g+forwardQ m*(n.g+forwardQ n*K))

def ReadBand (G : Book) (A : Span) (V : Band) :=
  ∀ i : ℕ, i < 2760 → A.hits (sourceCell i) → (G i).valid V

theorem ReadBand.sound (h : ReadBand G A V) (hc : A.has x.c) (h₀ : hit G x) : V.holds x := by
  obtain ⟨i,hi,hl,hr⟩ := h₀
  exact hr.enlarge (h i hi (hc.meet hl))

def nested (A B D : Span) := ((nextFrac A B).prod D).minus (decay A)
def more (A : Span) (V : Band) (D : Span) := V.gap.plus ((nextFrac A V.right).prod D)

/-- These tests have only chart values, source data and arithmetic as inputs. -/
inductive Source (G : Book) (A B D : Span) : Prop where
  | one (hB : 0 ≤ B.lo) (h₀ : 8.4 ≤ (A.plus B).lo)
      (L : Span) (hL : ReadRight G (A.plus B) L)
      (pay : (nested A B (L.plus shortEnd)).within D)
  | two (hB : 0 ≤ B.lo) (h₀ : A.hi ≤ 21)
      (U : Band) (hU : ReadBand G (A.plus B) U) (hp : 0 ≤ U.right.lo)
      (L : Span) (hL : ReadRight G ((A.plus B).plus U.right) L)
      (pay : (nested A B (more (A.plus B) U (L.plus shortEnd))).within D)
  | three (hB : 0 ≤ B.lo) (h₀ : A.hi ≤ 10)
      (U : Band) (hU : ReadBand G (A.plus B) U) (hp : 0 ≤ U.right.lo)
      (W : Band) (hW : ReadBand G ((A.plus B).plus U.right) W) (hq : 0 ≤ W.right.lo)
      (pay : (nested A B (more (A.plus B) U
        (more ((A.plus B).plus U.right) W longEnd))).within D)

theorem nested_sound (ha : A.has x.c) (hb : B.has x.R) (hp : 0 ≤ B.lo)
    (hc : C.has y) (he : F-x.dr+τ x.c=forwardQ x*y) (h : (nested A B C).within D) :
    D.has (F-x.dr) := by
  have hh := ((next_bound ha hb hp).prod hc (forwardQ_pos x)).minus (decay_bound ha)
  have he' : forwardQ x*y-τ x.c=F-x.dr := by linarith only [he]
  change (nested A B C).has (forwardQ x*y-τ x.c) at hh
  rw [he'] at hh
  exact hh.enlarge h

theorem more_sound (ha : A.has x.c) (hb : V.holds x) (hp : 0 ≤ V.right.lo)
    (hc : C.has y) : (more A V C).has (x.g+forwardQ x*y) :=
  hb.1.plus ((next_bound ha hb.2.2.2.2.2 hp).prod hc (forwardQ_pos x))

theorem Source.sound (h : Source G A B D) (hf : Future G x m n F) (ha : A.has x.c)
    (hb : B.has x.R) : D.has (F-x.dr) := by
  have hm : (A.plus B).has m.c := by rw [hf.next];exact ha.plus hb
  cases h with
  | one hB h₀ L hL pay =>
    obtain ⟨K,hK,he⟩ := hf.one (h₀.trans hm.1)
    exact nested_sound ha hb hB ((hL.sound hm hf.front).plus hK) he pay
  | two hB h₀ U hU hp L hL pay =>
    obtain ⟨h₁,h₂⟩ := hf.near (ha.2.trans h₀)
    have hu := hU.sound hm h₁
    have hn : ((A.plus B).plus U.right).has n.c := by
      rw [hf.second];exact hm.plus hu.2.2.2.2.2
    obtain ⟨K,hK,he⟩ := hf.two (ha.2.trans h₀)
    exact nested_sound ha hb hB (more_sound hm hu hp ((hL.sound hn h₂).plus hK)) he pay
  | three hB h₀ U hU hp W hW hq pay =>
    have hx := ha.2.trans h₀
    have hu := hU.sound hm (hf.near (hx.trans (by norm_num))).1
    have hn : ((A.plus B).plus U.right).has n.c := by
      rw [hf.second];exact hm.plus hu.2.2.2.2.2
    have hw := hW.sound hn (hf.core hx)
    obtain ⟨K,hK,he⟩ := hf.three hx
    exact nested_sound ha hb hB (more_sound hm hu hp (more_sound hn hw hq hK)) he pay

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end

-- V14RankFuture.lean
/-! The actual survival expansion at a cut uses only estimates from the
previous round. No force or position on the next round is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate Outer.Ranking
set_option maxRecDepth 45000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

variable {T : ℝ → ℝ} {a p q F : ℝ} {G : Book} {s : Run} {k : ℕ} {x m n : Cut}
    {t : Trial} {d : Mark}

theorem forwardQ_stats (T : ℝ → ℝ) (a p q : ℝ) : forwardQ (stats T a p q)=ratioQ p q := by
  simp only [forwardQ,stats,atCut,show p+(q-p)=q by ring]

theorem future_of_book (hb : Actual (hit G)) (ht : T ∈ classical.canonical)
    (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    Future G (stats T a p q) (stats T p q (rightN ht q))
      (stats T q (rightN ht q) (rightN ht (rightN ht q))) (averageForce classical T p) := by
  obtain ⟨_,_,hr,_,_,h₁,h₂⟩ := hb.neighbors ht ho hc he hw ha hp hq hn hm
  obtain ⟨hr',hr''⟩ := rightN_spec ht q
  obtain ⟨hs',hs''⟩ := rightN_spec ht (rightN ht q)
  have hq' := hw.1.trans hm.1.le
  have hᵣ := hq'.trans hr''.1.le
  have hₛ := hᵣ.trans hs''.1.le
  have z := located ht (ho _ ht).1 (hc _ ht) (he _ ht) hq' hw.2 hp hq hm
  have v (h : p ≤ 21) := located ht (ho _ ht).1 (hc _ ht) (he _ ht) hᵣ
    (show q ≤ 34.5 by linarith only [z.width,h]) hq hr' hr''
  have w (h : p ≤ 10) := located ht (ho _ ht).1 (hc _ ht) (he _ ht) hₛ
    (show rightN ht q ≤ 34.5 by
      linarith only [z.width,(v (by linarith only [h])).width,h]) hr' hs' hs''
  refine ⟨by simp only [stats,atCut];ring,by simp only [stats,atCut];ring,hr,h₁,h₂,?_,?_,?_⟩
  · intro h
    obtain ⟨K,hK,hf⟩ := first_expansion ht z h
    refine ⟨K,hK,?_⟩
    rw [forwardQ_stats]
    simp only [stats,atCut]
    linarith only [hf]
  · intro h
    obtain ⟨K,hK,hf⟩ := second_expansion ht z (v h) hw.1
    refine ⟨K,hK,?_⟩
    rw [forwardQ_stats,forwardQ_stats]
    simp only [stats,atCut]
    linarith only [hf]
  intro h
  obtain ⟨K,hK,hf⟩ := third_expansion ht z (v ((show p ≤ 10 from h).trans (by norm_num))) (w h) hw.1
  refine ⟨K,hK,?_⟩
  rw [forwardQ_stats,forwardQ_stats,forwardQ_stats]
  simp only [stats,atCut]
  linarith only [hf]

structure SourceTests (G : Book) (t : Trial) (k : ℕ) (d : Mark) : Prop where
  first : (t.trim (G d.row)).live →
    Source G (d.zone k) (t.trim (G d.row)).right t.first.source
  last : 12 ≤ k → ∀ i : ℕ, i<t.count → (t.subpiece (G d.row) d i).live →
    Source G (d.zone k) (t.subpiece (G d.row) d i).right (t.last i).source

structure ForceTests (G : Book) (t : Trial) (k : ℕ) (d : Mark) (x : Cut) (F : ℝ) : Prop where
  first : t.first.pressure.has F
  tie : t.tie.has x.e
  last : 12 ≤ k → ∀ i : ℕ, i<t.count →
    (t.subpiece (G d.row) d i).holds x → (t.last i).pressure.has F

theorem SourceTests.paid (h : SourceTests G t k d) (hp : ForceTests G t k d x F)
    (hf : Future G x m n F) (hd : d.tracks x) (ht : (t.trim (G d.row)).holds x) :
    Measured t k (G d.row) d x F := by
  refine ⟨⟨hp.first,(h.first ht.live).sound hf (hd.zone k) ht.2.2.2.2.2⟩,hp.tie,?_⟩
  intro h₀ i hi hx
  exact ⟨hp.last h₀ i hi hx,(h.last h₀ i hi hx.live).sound hf (hd.zone k) hx.2.2.2.2.2⟩

def Run.sourceTests (s : Run) :=
  ∀ k : ℕ, k<20 → ∀ d : Mark, d.size → s.admitted d →
    (s.book k d.row).live → (s.book k d.row).gap.hits (gapCell d.gap) →
      SourceTests (s.book k) (s.trial k d) k d

def Run.forceTests (s : Run) :=
  ∀ T ∈ classical.canonical, ∀ a p q : ℝ, p ∈ Icc (0:ℝ) 34.5 →
    a ∈ jumps T → p ∈ jumps T → q ∈ jumps T →
    MatrixProof.Next T a p → MatrixProof.Next T p q →
    ∀ k : ℕ, k<20 → Actual (hit (s.book k)) →
    ∀ d : Mark, d.tracks (stats T a p q) → s.admitted d →
      (s.book k d.row).holds (stats T a p q) →
      ForceTests (s.book k) (s.trial k d) k d (stats T a p q) (averageForce classical T p)



end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end

-- V14RankExport.lean
/-! The last book is obtained by decoding the released entries, so a
submission provides only the intermediate books, not a second target. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate Outer.Ranking
set_option maxRecDepth 45000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false

def selectRow (i : ℕ) : List Outer.Ranking.Entry → Option Outer.Ranking.Entry
  | [] => none
  | r::rs => if r.index=i then some r else selectRow i rs

theorem selectRow_found {i : ℕ} {rs : List Outer.Ranking.Entry} (h : ∃ r ∈ rs, r.index=i) :
    ∃ r ∈ rs, r.index=i ∧ selectRow i rs = some r := by
  induction rs with
  | nil => simp at h
  | cons a as ih =>
    by_cases ha : a.index=i
    · exact ⟨a,List.mem_cons_self,ha,by rw [selectRow,if_pos ha]⟩
    obtain ⟨r,hr,e⟩ := h
    have hm : r ∈ as := by
      rcases List.mem_cons.mp hr with rfl|h
      · exact False.elim (ha e)
      exact h
    obtain ⟨u,hu,f,g⟩ := ih ⟨r,hm,e⟩
    exact ⟨u,List.mem_cons_of_mem _ hu,f,by rw [selectRow,if_neg ha,g]⟩

def entryBand (r : Outer.Ranking.Entry) : Band :=
  ⟨⟨(2100+(r.first:ℝ))/500,(2101+(r.last:ℝ))/500⟩,
    ⟨Outer.Ranking.read Den r.el/1000000-1,Outer.Ranking.read Den r.eh/1000000-1⟩,
    broad.dl,
    ⟨Outer.Ranking.read Den r.dl/1000000,Outer.Ranking.read Den r.dh/1000000⟩,
    ⟨4.2,Outer.Ranking.read Den r.lh/1000000⟩,
    ⟨Outer.Ranking.read Den r.rl/1000000,Outer.Ranking.read Den r.rh/1000000⟩⟩


theorem entry_projection {r : Outer.Ranking.Entry} (h : r.first ≤ r.last) : Project (entryBand r) r := by
  refine ⟨h,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals dsimp only [entryBand];apply le_of_eq;ring



def Transitions (s : Run) :=
  ∀ k : ℕ, k<20 → ∀ d : Mark, d.size → s.admitted d →
    (s.book k d.row).live → (s.book k d.row).gap.hits (gapCell d.gap) →
    Checked (s.trial k d) (s.book k) k d (s.book (k+1) d.row)


end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end
