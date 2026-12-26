/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP105RankSource_T
public import WitsBenchmark.CP93CutFrame

@[expose] public section

-- the aperture of the signed atlas

/-! Recover the previous width and adjacent gaps from a signed atlas. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 45000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {G : Book} {C A : Span} {B : Band} {x u v : Cut} {f : ForceFrame}
    {T : ℝ → ℝ} {a p q m z K g : ℝ}

def LookBehind (G : Book) (A : Span) (K g : ℝ) := ∀ i : ℕ, i<2760 →
  (A.hits (sourceCell i) → (G i).left.hi ≤ K ∧ g ≤ (G i).gap.lo) ∧
  (A.turn.hits (sourceCell i) → (G i).right.hi ≤ K ∧ g ≤ (G i).gap.lo)

theorem LookBehind.read (h : LookBehind G A K g) (ha : A.has u.c) (hu : EitherRay (hit G) u) :
    u.L ≤ K ∧ g ≤ u.g := by
  rcases le_total 0 u.c with hp|hp
  · obtain ⟨i,hi,h₁,h₂⟩ := hu.1 hp
    obtain ⟨h₃,h₄⟩ := (h i hi).1 (ha.meet h₁)
    exact ⟨h₂.2.2.2.2.1.2.trans h₃,h₄.trans h₂.1.1⟩
  obtain ⟨i,hi,h₁,h₂⟩ := hu.2 hp
  obtain ⟨h₃,h₄⟩ := (h i hi).2 (ha.turn.meet h₁)
  exact ⟨h₂.2.2.2.2.2.2.trans h₃,h₄.trans h₂.1.1⟩

def LookAhead (G : Book) (C A : Span) (g : ℝ) :=
  (21 < C.hi → g ≤ 0) ∧
  ∀ i : ℕ, i < 2760 → A.hits (sourceCell i) → g ≤ (G i).gap.lo

theorem LookAhead.read (h : LookAhead G C A g) (hc : C.has x.c) (ha : A.has v.c)
    (hv : x.c ≤ 21 → hit G v) : g ≤ if x.c ≤ 21 then v.g else 0 := by
  split
  · next hp =>
      obtain ⟨i,hi,h₁,h₂⟩ := hv hp
      exact (h.2 i hi (ha.meet h₁)).trans h₂.1.1
  exact h.1 (lt_of_not_ge (fun he => by exact ‹¬ x.c ≤ 21› (hc.2.trans he)))

structure Corner (G : Book) (C : Span) (B : Band) (f : ForceFrame) : Prop where
  source : C.within ⟨f.l,f.h⟩
  gap : B.gap.within ⟨f.g,f.H⟩
  left : B.left.within ⟨f.L,f.U⟩
  right : B.right.within ⟨f.R,f.S⟩
  previous : LookBehind G (C.minus B.left) f.K f.leftGap
  next : LookAhead G C (C.plus B.right) f.rightGap

theorem Corner.hit (h : Corner G C B f) (ht : T ∈ classical.canonical)
    (hc : C.has p) (hb : B.holds (stats T a p q))
    (hl : EitherRay (Sweep.hit G) (stats T (leftN ht a) a p))
    (hr : p ≤ 21 → Sweep.hit G (stats T p q (rightN ht q))) :
    f.hit (leftN ht a) a p q (μ T p q-μ T a p) (μ T a p-μ T (leftN ht a) a) (rightGap ht p q) := by
  have h₁ : B.left.has (p-a) := hb.2.2.2.2.1
  have h₂ : B.right.has (q-p) := hb.2.2.2.2.2
  have ha : (C.minus B.left).has a := by
    have h₃ := hc.minus h₁
    rwa [show p-(p-a)=a by ring] at h₃
  have hq : (C.plus B.right).has q := by
    have h₃ := hc.plus h₂
    rwa [show p+(q-p)=q by ring] at h₃
  obtain ⟨hw,hg⟩ := h.previous.read ha hl
  exact ⟨hc.enlarge h.source,hb.1.enlarge h.gap,h₁.enlarge h.left,h₂.enlarge h.right,
    hw,hg,h.next.read (x:=stats T a p q) (v:=stats T p q (rightN ht q)) hc hq hr⟩

def sumsFit (f : ForceFrame) (A : Span) (T : ℝ → ℝ) (a p q : ℝ) :=
  A.lo+f.deducted ≤ mesh T a p q f.b f.j ∧ mesh T a p q f.B f.J ≤ A.hi-f.added

theorem Corner.pressure (h : Corner G C B f) (hs : f.valid)
    (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5) (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) (hg : Actual (Sweep.hit G))
    (hz : C.has p) (hb : B.holds (stats T a p q)) (hd : sumsFit f A T a p q) :
    A.has (averageForce classical T p) := by
  obtain ⟨_,hl,_,_,_,hr,_⟩ := hg.neighbors ht ho hc he hw ha hp hq hn hm
  have hh := h.hit ht hz hb hl (fun h₀ => (hr h₀).1)
  have e := ForceFrame.physical ht ho hc he hw ha hp hq hn hm hs hh
  exact ⟨by linarith only [e.1,hd.1],by linarith only [e.2,hd.2]⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end

/-! The two half-risk intervals and the two endpoint corrections determine
an interval for the imbalance, including the unrecovered half-risks. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 45000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {G : Book} {A B C D : Span} {T : ℝ → ℝ} {a p q c e g z V : ℝ}

def credit (A : Span) (V : ℝ) : Span :=
  ⟨0.04*0.021*A.lo^2,0.04*(0.042*A.hi^2+(0.042-0.021)*V)⟩

theorem credit_bound (hc : z ∈ creditRange classical a p c)
    (hh : A.has |c-meanX classical a p|) (hp : 0 ≤ A.lo)
    (hv : Outer.Debit.Source.variance classical a p ≤ V) : (credit A V).has z := by
  have h₁ := pow_le_pow_left₀ hp hh.1 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hh.2 2
  rw [sq_abs] at h₁ h₂
  unfold creditRange at hc
  refine ⟨?_,?_⟩ <;> dsimp only [credit] <;> linarith only [hc.1,hc.2,h₁,h₂,hv]

def IntervalScale (A B C : Span) :=
  0 < A.lo ∧
  0.08*A.lo*B.lo ≤ C.lo ∧ 0.08*A.hi*B.lo ≤ C.lo ∧
  C.hi ≤ 0.08*A.lo*B.hi ∧ C.hi ≤ 0.08*A.hi*B.hi

theorem IntervalScale.divide (h : IntervalScale A B C) (hg : A.has g)
    (hc : C.has (0.08*g*e)) : B.has e := by
  have hp := mul_pos (by norm_num : (0:ℝ)<0.08) (h.1.trans_le hg.1)
  have h₁ := mul_le_mul_of_nonneg_left hg.1 (by norm_num : (0:ℝ) ≤ 0.08)
  have h₂ := mul_le_mul_of_nonneg_left hg.2 (by norm_num : (0:ℝ) ≤ 0.08)
  have h₃ : 0.08*g*B.lo ≤ C.lo := by
    rcases le_total 0 B.lo with h'|h'
    · exact (mul_le_mul_of_nonneg_right h₂ h').trans h.2.2.1
    exact (mul_le_mul_of_nonpos_right h₁ h').trans h.2.1
  have h₄ : C.hi ≤ 0.08*g*B.hi := by
    rcases le_total 0 B.hi with h'|h'
    · exact h.2.2.2.1.trans (mul_le_mul_of_nonneg_right h₁ h')
    exact h.2.2.2.2.trans (mul_le_mul_of_nonpos_right h₂ h')
  exact ⟨le_of_mul_le_mul_left (h₃.trans hc.1) hp,
    le_of_mul_le_mul_left (hc.2.trans h₄) hp⟩

structure Debit where
  distance : Span
  variance : ℝ
  reflected : Span
  direct : Span

def Debit.cost (w : Debit) := credit w.distance w.variance
def Debit.risk (w : Debit) := w.reflected.plus w.direct
def Debit.test (w : Debit) (T : ℝ → ℝ) (a p c : ℝ) :=
  0 ≤ w.distance.lo ∧ w.distance.has |c-meanX classical a p| ∧
  Outer.Debit.Source.variance classical a p ≤ w.variance ∧
  w.reflected.has (halfPaid (Adjacent.turn (signal T a p) 0)) ∧
  w.direct.has (halfPaid (signal T a p))

variable {w u : Debit}
theorem Debit.test.risk (h : w.test T a p c) : w.risk.has (paidMean T a p) :=
  h.2.2.2.1.plus h.2.2.2.2

theorem Debit.test.cost (h : w.test T a p c) (hz : z ∈ creditRange classical a p c) :
    w.cost.has z := credit_bound hz h.2.1 h.1 h.2.2.1

/-- Combine the two positive halves first, add the omitted remainder
once, then intersect with the independently proved whole-risk cap. -/
def Debit.whole (w : Debit) : Span := ⟨w.risk.lo,min 0.30 (w.risk.hi+0.000118)⟩

theorem Debit.test.whole (h : w.test T a p c) (hv : Window T a p)
    (ht : T ∈ classical.canonical) (ha : 4.2 < T a-leftSignal T a)
    (h₀ : a ≤ 34.5) (hp : 0 ≤ p) (hc : cheap T a p) :
    w.whole.has (R (classical.fit T) (μ T a p)) := by
  have h₁ := hv.mean_residual ht ha h₀ hp hc
  have h₂ := hv.mean_risk ht hc
  rw [shift_mean_risk ht] at h₂
  exact ⟨h.risk.1.trans (sub_nonneg.mp h₁.1),le_min h₂ (by linarith only [h₁.2,h.risk.2])⟩

def score (w u : Debit) :=
  ((u.whole.minus w.whole).plus w.cost).minus u.cost

theorem tie_bounds (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hl : w.test T a p p) (hr : u.test T p q p)
    (hg : A.has (stats T a p q).g) (hi : IntervalScale A B (score w u)) :
    B.has (stats T a p q).e := by
  obtain ⟨l,r⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have hₐ := ray_jump ht ho hc he (hn.1.le.trans hw.2) (by linarith only [hw.1]) ha hp hn
  have h₀ := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) hw.1
    (hn.1.le.trans hw.2) ha hp hn).1
  have h₁ := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht) (hw.1.trans hm.1.le) hw.2 hp hq hm).1
  have h₂ := hl.whole l ht hₐ (hn.1.le.trans hw.2) hw.1 h₀
  have h₃ := hr.whole r ht l.jump hw.2 (hw.1.trans hm.1.le) h₁
  obtain ⟨c',hc',d',hd',_,_,h⟩ := both_ties ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  apply hi.divide hg
  change (score w u).has (0.08*(μ T p q-μ T a p)*(p-(μ T p q+μ T a p)/2))
  rw [add_comm (μ T p q) (μ T a p)]
  unfold μ
  rw [h]
  exact ((h₃.minus h₂).plus (hl.cost hc')).minus (hr.cost hd')

def filtered (d : Mark) :=
  d.gap ∈ Icc (firstCandidate d.row) (lastCandidate d.row) ∧ d.gap ≤ pressureLast d.row

theorem marked_actual (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual (fun x => ∃ d : Mark, d.tracks x ∧ filtered d) := by
  intro T ht a p q hw ha hp hq hn hm
  obtain ⟨i,m,j,hi,hj⟩ := pressure_bins ho hc he T ht a p q hw ha hp hq hn hm
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hi
  refine ⟨⟨i,m,j⟩,⟨⟨h₁,h₂,h₅⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩,h₈,hj⟩ <;>
    dsimp [splitCell,gapCell] <;> linarith only [h₃,h₄,h₆,h₇]


end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end

/-! Pressure input from two Hermite columns at the lower and upper mass
corners. The outgoing force is derived for the actual policy at each step. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 45000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

def Stencils (G : Book) (C : Span) (B : Band) (A : Span) :=
  ∃ (f : ForceFrame) (u v : Stencil), Corner G C B f ∧ f.valid ∧ 0 < f.L ∧ 0 < f.R ∧
    u.valid f f.b f.j ∧ v.valid f f.B f.J ∧ (Span.mk (f.pressureLo u) (f.pressureHi v)).within A

variable {G : Book} {C A : Span} {B : Band} {s : Run}
    {T : ℝ → ℝ} {a p q : ℝ} {d : Mark} {k : ℕ}

theorem Stencils.paid (h : Stencils G C B A)
    (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5) (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) (hg : Actual (hit G))
    (hz : C.has p) (hb : B.holds (stats T a p q)) :
    A.has (averageForce classical T p) := by
  obtain ⟨f,u,v,hf,hs,hL,hR,hu,hv,hA⟩ := h
  obtain ⟨_,hl,_,_,_,hr,_⟩ := hg.neighbors ht ho hc he hw ha hp hq hn hm
  have hh := hf.hit ht hz hb hl (fun h₀ => (hr h₀).1)
  exact Span.has.enlarge (a:=⟨f.pressureLo u,f.pressureHi v⟩)
    (stencil_force ht ho hc he hw ha hp hq hn hm hs hL hR hh hu hv) hA

def Trial.entrance (t : Trial) (B : Band) (d : Mark) :=
  {t.trim B with gap:=B.gap.clip (gapCell d.gap)}

structure ColumnTests (G : Book) (t : Trial) (k : ℕ) (d : Mark) : Prop where
  first : (t.entrance (G d.row) d).live →
    Stencils G (d.zone k) (t.entrance (G d.row) d) t.first.pressure
  last : 12 ≤ k → ∀ i : ℕ, i<t.count → (t.subpiece (G d.row) d i).live →
    Stencils G (d.zone k) (t.subpiece (G d.row) d i) (t.last i).pressure

def Run.columns (s : Run) :=
  ∀ k : ℕ, k<20 → ∀ d : Mark, d.size → s.admitted d →
    (s.book k d.row).live → (s.book k d.row).gap.hits (gapCell d.gap) →
      ColumnTests (s.book k) (s.trial k d) k d

def Run.fees (s : Run) :=
  ∀ T ∈ classical.canonical, ∀ a p q : ℝ, p ∈ Icc (0:ℝ) 34.5 →
    a ∈ jumps T → p ∈ jumps T → q ∈ jumps T →
    MatrixProof.Next T a p → MatrixProof.Next T p q →
    ∀ k : ℕ, k<20 → Actual (hit (s.book k)) →
    ∀ d : Mark, d.tracks (stats T a p q) → s.admitted d →
    ((s.trial k d).entrance (s.book k d.row) d).holds (stats T a p q) →
    ((s.trial k d).entrance (s.book k d.row) d).off.within (s.trial k d).tie ∨
    ∃ w u : Debit, w.test T a p p ∧ u.test T p q p ∧
      IntervalScale ((s.book k d.row).gap.clip (gapCell d.gap)) (s.trial k d).tie (score w u)



end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end
