/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17LightTie

@[expose] public section

/-! E.17, light route: the integer contraction of one box, plan trees with splits of the gap and
of the offset, and the soundness of the checker. `Plan.check` is a Boolean function on integers;
`Plan.sound` turns it into a statement about every state of a canonical optimum in the box. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {G : Book} {T : ℝ → ℝ} {a p q : ℝ} {t : Tabs} {r : RTabs} {k : Ctx} {m : TC} {x : Cut}
  {W Y Z : IB}

/-! ### Exact steps -/
def lawI (Z : IB) : IB :=
  let h := Z.gap.half
  let e := (Z.off.clip (Z.dl.minus h)).clip (h.minus Z.dr)
  let g := Z.gap.clip (Z.dl.plus Z.dr)
  ⟨g,e,Z.dl.clip (g.half.plus e),Z.dr.clip (g.half.minus e),Z.left,Z.right⟩
def nearI (k : Ctx) (Z : IB) : IB :=
  {Z with left := Z.left.clip (Z.dl.plus k.l), right := Z.right.clip (Z.dr.plus k.r)}

theorem lawI_ok (hl : Law x) (h : Z.re.holds x) : (lawI Z).re.holds x := by
  obtain ⟨hg,he,hdl,hdr,hL,hR⟩ := h
  have hg₀ : Z.gap.re.has x.g := hg
  have h₁ := IS.minus_ok (A:=Z.dl) hdl (IS.half_ok hg₀)
  have h₂ := IS.minus_ok (IS.half_ok hg₀) (B:=Z.dr) hdr
  have h₃ := IS.plus_ok (A:=Z.dl) hdl (B:=Z.dr) hdr
  rw [show x.dl-x.g/2=x.e by linarith only [hl.left]] at h₁
  rw [show x.g/2-x.dr=x.e by linarith only [hl.right]] at h₂
  rw [show x.dl+x.dr=x.g by linarith only [hl.left,hl.right]] at h₃
  have he' := IS.clip_ok (IS.clip_ok (A:=Z.off) he h₁) h₂
  have hg' := IS.clip_ok hg₀ h₃
  refine ⟨hg',he',IS.clip_ok (A:=Z.dl) hdl ?_,IS.clip_ok (A:=Z.dr) hdr ?_,hL,hR⟩
  · rw [hl.left];exact IS.plus_ok (IS.half_ok hg') he'
  rw [hl.right];exact IS.minus_ok (IS.half_ok hg') he'

theorem nearI_ok {s : Spot G T a p q} (kn : Known s k) (h : Z.re.holds (stats T a p q)) :
    (nearI k Z).re.holds (stats T a p q) := by
  obtain ⟨hg,he,hdl,hdr,hL,hR⟩ := h
  refine ⟨hg,he,hdl,hdr,IS.clip_ok (A:=Z.left) hL ?_,IS.clip_ok (A:=Z.right) hR ?_⟩
  · have h₁ := IS.plus_ok (A:=Z.dl) hdl kn.prev
    have e : (stats T a p q).dl+(stats T (leftN s.ht a) a p).dr = (stats T a p q).L := by
      simp only [stats,Outer.Ranking.atCut];ring
    rwa [e] at h₁
  have h₁ := IS.plus_ok (A:=Z.dr) hdr kn.next
  have e : (stats T a p q).dr+(stats T p q (rightN s.ht q)).dl = (stats T a p q).R := by
    simp only [stats,Outer.Ranking.atCut];ring
  rwa [e] at h₁

/-! ### The source force of a box -/
def fracI (t : Tabs) (k : Ctx) (Z : IB) : IS :=
  ⟨t.qlo (kup (k.c.hi+Z.right.hi))*2097152000/t.qhi (kdn k.c.hi),
    cup (t.qhi (kdn (k.c.lo+Z.right.lo))*2097152000) (t.qlo (kup k.c.lo))⟩
def srcI (t : Tabs) (k : Ctx) (Z : IB) : IS :=
  let f := fracI t k Z
  ⟨dn f.lo k.piece.lo-k.tau.hi,up f.hi k.piece.hi-k.tau.lo⟩
def srcTest (t : Tabs) (k : Ctx) (Z : IB) : Bool :=
  decide (0 ≤ k.piece.lo ∧ 0 < t.qlo (kup k.c.lo) ∧ 0 < t.qhi (kdn k.c.hi) ∧
    0 ≤ t.qlo (kup (k.c.hi+Z.right.hi)) ∧ 0 ≤ Z.right.lo)

theorem frac_ok (ok : t.OK) {R : ℝ} (hp : k.c.re.has p) (hR : Z.right.re.has R) (h : srcTest t k Z = true) :
    0 ≤ rd (fracI t k Z).lo ∧ (fracI t k Z).re.has (ratioQ p (p+R)) := by
  simp only [srcTest,decide_eq_true_eq] at h
  obtain ⟨_,q₀,q₁,q₂,r₀⟩ := h
  obtain ⟨κ,hκ,hq⟩ := ok.tail
  have Q (x : ℝ) : 0 < Q₀ x := Geo.tpos _ _
  have hb := next_bound hp hR (rd_nonneg r₀)
  have m₁ := (hq (k.c.hi+Z.right.hi)).1
  have m₂ := (hq (k.c.lo+Z.right.lo)).2
  rw [rd_add] at m₁ m₂
  have c₀ : (0:ℝ) < t.qlo (kup k.c.lo) := by exact_mod_cast q₀
  have c₁ : (0:ℝ) < t.qhi (kdn k.c.hi) := by exact_mod_cast q₁
  have c₂ : (0:ℝ) ≤ t.qlo (kup (k.c.hi+Z.right.hi)) := by exact_mod_cast q₂
  refine ⟨rd_nonneg (Int.ediv_nonneg (mul_nonneg q₂ (by norm_num)) q₁.le),?_,?_⟩
  · refine (rd_floor q₁).trans (le_trans ?_ hb.1)
    change _ ≤ Q₀ (rd k.c.hi+rd Z.right.hi)/Q₀ (rd k.c.hi)
    push_cast
    rw [mul_div_mul_right _ _ (by norm_num : (2097152000:ℝ) ≠ 0),
      ←mul_div_mul_left (Q₀ (rd k.c.hi+rd Z.right.hi)) _ hκ.ne']
    exact div_le_div₀ (mul_pos hκ (Q _)).le m₁ (mul_pos hκ (Q _)) (hq k.c.hi).2
  refine le_trans (hb.2.trans ?_) (rd_cup q₀)
  change Q₀ (rd k.c.lo+rd Z.right.lo)/Q₀ (rd k.c.lo) ≤ _
  push_cast
  rw [mul_div_mul_right _ _ (by norm_num : (2097152000:ℝ) ≠ 0),
    ←mul_div_mul_left (Q₀ (rd k.c.lo+rd Z.right.lo)) _ hκ.ne']
  exact div_le_div₀ ((mul_pos hκ (Q _)).le.trans m₂) m₂ c₀ (hq k.c.lo).1

theorem src_ok (ok : t.OK) {s : Spot G T a p q} (kn : Known s k) (hz : Z.re.holds (stats T a p q))
    (h : srcTest t k Z = true) :
    (srcI t k Z).re.has (averageForce classical T p-(stats T a p q).dr) := by
  have h₀ := h
  simp only [srcTest,decide_eq_true_eq] at h₀
  obtain ⟨p₀,_⟩ := h₀
  have hR : Z.right.re.has (stats T a p q).R := hz.2.2.2.2.2
  obtain ⟨f₀,f₁,f₂⟩ := frac_ok ok kn.pos hR h
  change rd (fracI t k Z).lo ≤ forwardQ (stats T a p q) at f₁
  change forwardQ (stats T a p q) ≤ rd (fracI t k Z).hi at f₂
  obtain ⟨y,⟨y₁,y₂⟩,he⟩ := kn.src
  change rd k.piece.lo ≤ y at y₁
  change y ≤ rd k.piece.hi at y₂
  have hy := (rd_nonneg p₀).trans y₁
  have t₁ : rd k.tau.lo ≤ τ p := kn.tau.1
  have t₂ : τ p ≤ rd k.tau.hi := kn.tau.2
  have d₁ := dn_ok f₁ y₁ f₀ hy
  have d₂ := up_ok f₂ y₂ (f₀.trans f₁) hy
  constructor
  · change rd (dn (fracI t k Z).lo k.piece.lo-k.tau.hi) ≤ _
    rw [rd_sub]
    linarith only [he,d₁,t₂]
  change _ ≤ rd (up (fracI t k Z).hi k.piece.hi-k.tau.lo)
  rw [rd_sub]
  linarith only [he,d₂,t₁]

/-! ### One box -/
/-- Untrusted hints of a leaf: two force hints and two ratio hints. -/
structure Tip where
  h : Hint
  h' : Hint
  d : Rat
  u : Rat

def Tip.good (i : Tip) (t : Tabs) (r : RTabs) (k : Ctx) (m : TC) (Z : IB) : Bool :=
  Z.sane k && (i.h.fits t Z.gap && (i.h'.fits t Z.gap && (lowTest t k Z i.h && (highTest t k Z i.h' &&
    (ratioTest t i.h i.h' i.d i.u && (classTest r m k && srcTest t k Z))))))

def Tip.pull (i : Tip) (t : Tabs) (r : RTabs) (k : Ctx) (m : TC) (Z : IB) : IS :=
  (Z.off.clip ((Z.gap.half.plus (srcI t k Z)).minus
    (IS.mk (forceLo t k Z i.h i.h') (forceHi t k Z i.h')))).clip
      (IS.mk (divLo Z.gap (tieLo r m Z i.d i.u)) (divHi Z.gap (tieHi r m Z i.d i.u)))
def Tip.act (i : Tip) (t : Tabs) (r : RTabs) (k : Ctx) (m : TC) (Z : IB) : IB :=
  nearI k (lawI ⟨Z.gap,i.pull t r k m Z,Z.dl,Z.dr,Z.left,Z.right⟩)

def IB.sub (Z W : IB) : Bool :=
  Z.gap.sub W.gap && (Z.off.sub W.off && (Z.dl.sub W.dl && (Z.dr.sub W.dr &&
    (Z.left.sub W.left && Z.right.sub W.right))))
def IB.live (Z : IB) : Bool :=
  Z.gap.live && (Z.off.live && (Z.dl.live && (Z.dr.live && (Z.left.live && Z.right.live))))
/-- Either no state is left in the box, or the box is inside the target. -/
def IB.done (Z W : IB) : Bool := !Z.live || Z.sub W

theorem IB.done_ok (h : Z.done W = true) (hz : Z.re.holds x) : W.re.holds x := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hz
  simp only [IB.done,IB.live,IB.sub,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true] at h
  rcases h with h|⟨g₁,g₂,g₃,g₄,g₅,g₆⟩
  · rw [IS.live_ok (A:=Z.gap) h₁,IS.live_ok (A:=Z.off) h₂,IS.live_ok (A:=Z.dl) h₃,
      IS.live_ok (A:=Z.dr) h₄,IS.live_ok (A:=Z.left) h₅,IS.live_ok (A:=Z.right) h₆] at h
    exact absurd h (by decide)
  exact ⟨IS.sub_ok g₁ h₁,IS.sub_ok g₂ h₂,IS.sub_ok g₃ h₃,IS.sub_ok g₄ h₄,IS.sub_ok g₅ h₅,IS.sub_ok g₆ h₆⟩

/-- All facts about the tables and about one source interval that the checker relies on. -/
structure Facts (t : Tabs) (r : RTabs) (k : Ctx) (m : TC) : Prop where
  tabs : t.OK
  risks : r.OK
  num : k.Num
  tie : m.Num k

theorem Tip.act_ok {i : Tip} (f : Facts t r k m) (s : Spot G T a p q) (kn : Known s k)
    (md : Sided T a p q m) (hg : i.good t r k m Z = true) (hz : Z.re.holds (stats T a p q)) :
    (i.act t r k m Z).re.holds (stats T a p q) := by
  simp only [Tip.good,Bool.and_eq_true] at hg
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hg
  have hl := Sweep.law T a p q
  have hF := force_ok f.tabs s f.num kn hz h₀ h₁ h₂ h₃ h₄
  have hE := tie_ok f.tabs f.risks s f.num kn f.tie md hz h₀ h₁ h₂ h₃ h₄ h₅ h₆
  have hS := src_ok f.tabs kn hz h₇
  have hG : Z.gap.re.has (stats T a p q).g := hz.1
  have hO : Z.off.re.has (stats T a p q).e := hz.2.1
  have h₈ := IS.minus_ok (IS.plus_ok (IS.half_ok hG) hS) hF
  rw [show (stats T a p q).g/2+(averageForce classical T p-(stats T a p q).dr)-averageForce classical T p =
    (stats T a p q).e by linarith only [hl.right]] at h₈
  exact nearI_ok kn (lawI_ok hl ⟨hz.1,IS.clip_ok (IS.clip_ok hO h₈) hE,hz.2.2⟩)

/-! ### Plan trees -/
/-- One source interval with everything that the box test reads about it. -/
structure View where
  k : Ctx
  m : TC

inductive Plan
  | done
  | act (i : Tip) (P : Plan)
  | gap (s : ℤ) (A B : Plan)
  | off (s : ℤ) (A B : Plan)
  | src (s : ℤ) (A B : Plan)
  | use (i : ℕ) (P : Plan)

def IB.gapTo (Z : IB) (s : ℤ) : IB := {Z with gap := ⟨Z.gap.lo,s⟩}
def IB.gapFrom (Z : IB) (s : ℤ) : IB := {Z with gap := ⟨s,Z.gap.hi⟩}
def IB.offTo (Z : IB) (s : ℤ) : IB := {Z with off := ⟨Z.off.lo,s⟩}
def IB.offFrom (Z : IB) (s : ℤ) : IB := {Z with off := ⟨s,Z.off.hi⟩}

def tidy (k : Ctx) (Z : IB) : IB := nearI k (lawI Z)

def Plan.check (t : Tabs) (r : RTabs) (vs : List View) (W : IB) : Plan → View → IS → IB → Bool
  | .done,v,_,Z => (tidy v.k Z).done W
  | .act i P,v,C,Z => i.good t r v.k v.m (tidy v.k Z) && P.check t r vs W v C (i.act t r v.k v.m (tidy v.k Z))
  | .gap s A B,v,C,Z => A.check t r vs W v C (Z.gapTo s) && B.check t r vs W v C (Z.gapFrom s)
  | .off s A B,v,C,Z => A.check t r vs W v C (Z.offTo s) && B.check t r vs W v C (Z.offFrom s)
  | .src s A B,v,C,Z => A.check t r vs W v ⟨C.lo,s⟩ Z && B.check t r vs W v ⟨s,C.hi⟩ Z
  | .use i P,_,C,Z => match vs[i]? with
    | some v => C.sub v.k.c && P.check t r vs W v C Z
    | none => false

/-- What is known about the cut `p` in the view `v`. -/
structure View.Ok (s : Spot G T a p q) (v : View) : Prop where
  num : v.k.Num
  tie : v.m.Num v.k
  real : v.k.c.re.has p → Known s v.k ∧ Sided T a p q v.m

/-- The contraction lemma in integers: a checked plan proves that every state of the box is in
the target. The splits cover the whole box and the whole source interval. -/
theorem Plan.sound (ok : t.OK) (rk : r.OK) (s : Spot G T a p q) {vs : List View}
    (hv : ∀ v ∈ vs, v.Ok s) {P : Plan} : ∀ {v : View} {C : IS} {Z : IB}, v.Ok s → v.k.c.re.has p → C.re.has p →
      P.check t r vs W v C Z = true → Z.re.holds (stats T a p q) → W.re.holds (stats T a p q) := by
  have hl := Sweep.law T a p q
  induction P with
  | done =>
    intro v C Z o hp _ h hz
    exact IB.done_ok h (nearI_ok (o.real hp).1 (lawI_ok hl hz))
  | act i P ih =>
    intro v C Z o hp hc h hz
    simp only [Plan.check,Bool.and_eq_true] at h
    obtain ⟨kn,md⟩ := o.real hp
    exact ih o hp hc h.2 (i.act_ok ⟨ok,rk,o.num,o.tie⟩ s kn md h.1 (nearI_ok kn (lawI_ok hl hz)))
  | gap c A B iha ihb =>
    intro v C Z o hp hc h hz
    simp only [Plan.check,Bool.and_eq_true] at h
    obtain ⟨h₁,h₂⟩ := hz
    rcases le_total (stats T a p q).g (rd c) with hh|hh
    · exact iha o hp hc h.1 ⟨⟨h₁.1,hh⟩,h₂⟩
    exact ihb o hp hc h.2 ⟨⟨hh,h₁.2⟩,h₂⟩
  | off c A B iha ihb =>
    intro v C Z o hp hc h hz
    simp only [Plan.check,Bool.and_eq_true] at h
    obtain ⟨h₀,h₁,h₂⟩ := hz
    rcases le_total (stats T a p q).e (rd c) with hh|hh
    · exact iha o hp hc h.1 ⟨h₀,⟨h₁.1,hh⟩,h₂⟩
    exact ihb o hp hc h.2 ⟨h₀,⟨hh,h₁.2⟩,h₂⟩
  | src c A B iha ihb =>
    intro v C Z o hp hc h hz
    simp only [Plan.check,Bool.and_eq_true] at h
    rcases le_total p (rd c) with hh|hh
    · exact iha (C:=⟨C.lo,c⟩) o hp ⟨hc.1,hh⟩ h.1 hz
    exact ihb (C:=⟨c,C.hi⟩) o hp ⟨hh,hc.2⟩ h.2 hz
  | use i P ih =>
    intro v C Z o hp hc h hz
    rw [Plan.check] at h
    split at h
    · next v' hi =>
      simp only [Bool.and_eq_true] at h
      exact ih (hv v' (List.mem_of_getElem? hi)) (IS.sub_ok h.1 hc) hc h.2 hz
    exact absurd h (by decide)

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light
end
