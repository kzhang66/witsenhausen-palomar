/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17SeedA_T
public import WitsBenchmark.E17FeeCards_T

@[expose] public section

/-! E.17, light route: exclusion of slabs from a box table.

`Void C Z` : no cut of a canonical optimum has its position in `C` and its state in `Z`.
`Shrinks G W C Z` : a finite contraction argument from `Z` into `W`, relative to a table `G` that
already contains every state (`W` empty: `Z` is refuted). The force enters only through `Stencils` (hence `ForceFrame.physical`), the
tie only through `Card` and `IntervalScale` (hence `tie_bounds`), the source force only through
`Source`, the neighbours only through `Query`. A box that is too wide for one force frame is split
by `gap`; both parts must then be refuted, so every cell of the range is used. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false

variable {G H : Book} {C D A B R l r : Span} {Z W : Band} {x u v m n : Cut} {F t : ℝ}

/-! ### Excluding a part of a table -/

def Void (C : Span) (Z : Band) : Prop := Actual (fun x => C.has x.c → Z.holds x → False)

/-- What may be removed from row `i` of `G`: the states of `G i` that are not in `H i`. -/
theorem _root_.Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Actual.exclude (h : Actual (hit G))
    (e : ∀ i < 2760, Actual (fun x => (sourceCell i).has x.c → (G i).holds x → ¬ (H i).holds x → False)) :
    Actual (hit H) := by
  intro T ht a p q hw ha hp hq hn hm
  obtain ⟨i,hi,hc,hx⟩ := h T ht a p q hw ha hp hq hn hm
  exact ⟨i,hi,hc,by_contra fun z => e i hi T ht a p q hw ha hp hq hn hm hc hx z⟩

/-- The six coordinates of a box, and the two faces of each. -/
inductive Side | gap | off | dl | dr | left | right

def Band.get (Z : Band) : Side → Span
  | .gap => Z.gap | .off => Z.off | .dl => Z.dl | .dr => Z.dr | .left => Z.left | .right => Z.right
def Band.set (Z : Band) : Side → Span → Band
  | .gap, a => {Z with gap := a} | .off, a => {Z with off := a} | .dl, a => {Z with dl := a}
  | .dr, a => {Z with dr := a} | .left, a => {Z with left := a} | .right, a => {Z with right := a}
def Side.read : Side → Cut → ℝ
  | .gap, x => x.g | .off, x => x.e | .dl, x => x.dl | .dr, x => x.dr | .left, x => x.L | .right, x => x.R

theorem Band.holds.get (h : Z.holds x) (s : Side) : (Z.get s).has (s.read x) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  cases s <;> assumption
theorem Band.holds.set (h : Z.holds x) {s : Side} (ha : A.has (s.read x)) : (Z.set s A).holds x := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  cases s
  · exact ⟨ha,h₂,h₃,h₄,h₅,h₆⟩
  · exact ⟨h₁,ha,h₃,h₄,h₅,h₆⟩
  · exact ⟨h₁,h₂,ha,h₄,h₅,h₆⟩
  · exact ⟨h₁,h₂,h₃,ha,h₅,h₆⟩
  · exact ⟨h₁,h₂,h₃,h₄,ha,h₆⟩
  exact ⟨h₁,h₂,h₃,h₄,h₅,ha⟩

/-- The part of a box below, or above, the value `t` of one coordinate. -/
def Band.below (Z : Band) (s : Side) (t : ℝ) := Z.set s ⟨(Z.get s).lo,t⟩
def Band.above (Z : Band) (s : Side) (t : ℝ) := Z.set s ⟨t,(Z.get s).hi⟩

theorem Band.holds.split (h : Z.holds x) (s : Side) (t : ℝ) :
    (Z.below s t).holds x ∨ (Z.above s t).holds x := by
  have hs := h.get s
  rcases le_total (s.read x) t with ht|ht
  · exact .inl (h.set ⟨hs.1,ht⟩)
  exact .inr (h.set ⟨ht,hs.2⟩)

theorem Void.split {s : Side} (h₁ : Void C (Z.below s t)) (h₂ : Void C (Z.above s t)) : Void C Z := by
  intro T ht a p q hw ha hp hq hn hm hc hx
  rcases hx.split s t with h|h
  · exact h₁ T ht a p q hw ha hp hq hn hm hc h
  exact h₂ T ht a p q hw ha hp hq hn hm hc h

theorem Void.within (h : Void D W) (hc : C.within D) (hz : Z.valid W) : Void C Z :=
  fun T ht a p q hw ha hp hq hn hm h₁ h₂ =>
    h T ht a p q hw ha hp hq hn hm (h₁.enlarge hc) (h₂.enlarge hz)

/-- One step of the sweep. In the rows `[j,k)` one slab is removed at one face: the states below
`t` (`up = true`) or above `t`. Every other row stays as it is. -/
def shave (G : Book) (j k : ℕ) (s : Side) (up : Bool) (t : ℝ) : Book := fun i =>
  if j ≤ i ∧ i < k then (if up then (G i).above s t else (G i).below s t) else G i

theorem _root_.Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Actual.shave (h : Actual (hit G)) (j k : ℕ) (s : Side) (up : Bool) (t : ℝ)
    (e : ∀ i < 2760, j ≤ i → i < k →
      Void (sourceCell i) (if up then (G i).below s t else (G i).above s t)) :
    Actual (hit (shave G j k s up t)) := by
  apply h.exclude
  intro i hi T ht a p q hw ha hp hq hn hm hc hx hz
  by_cases hr : j ≤ i ∧ i < k
  · have hv := e i hi hr.1 hr.2 T ht a p q hw ha hp hq hn hm hc
    simp only [Sweep.shave,if_pos hr] at hz
    cases up
    · rcases hx.split s t with h₁|h₁
      · exact hz h₁
      exact hv h₁
    rcases hx.split s t with h₁|h₁
    · exact hv h₁
    exact hz h₁
  simp only [Sweep.shave,if_neg hr] at hz
  exact hz hx

/-! ### Refutation of a box by contraction -/

/-- The consequences of `dl = g/2+e`, `dr = g/2-e` for a box. -/
def lawful (Z : Band) : Band :=
  let e := (Z.off.clip (Z.dl.minus Z.gap.half)).clip (Z.gap.half.minus Z.dr)
  let g := Z.gap.clip (Z.dl.plus Z.dr)
  ⟨g,e,Z.dl.clip (g.half.plus e),Z.dr.clip (g.half.minus e),Z.left,Z.right⟩

theorem lawful_sound (hl : Law x) (h : Z.holds x) : (lawful Z).holds x := by
  obtain ⟨hg,he,hdl,hdr,hL,hR⟩ := h
  have h₁ := hdl.minus hg.half
  have h₂ := hg.half.minus hdr
  have h₃ := hdl.plus hdr
  rw [show x.dl-x.g/2=x.e by linarith only [hl.left]] at h₁
  rw [show x.g/2-x.dr=x.e by linarith only [hl.right]] at h₂
  rw [show x.dl+x.dr=x.g by linarith only [hl.left,hl.right]] at h₃
  have he' := (he.clip h₁).clip h₂
  have hg' := hg.clip h₃
  refine ⟨hg',he',hdl.clip ?_,hdr.clip ?_,hL,hR⟩
  · rw [hl.left];exact hg'.half.plus he'
  rw [hl.right];exact hg'.half.minus he'

/-- The offset left by the force `F ∈ A` and the source force `F-dr ∈ R`. -/
def pressed (Z : Band) (A R : Span) : Band :=
  {Z with off := Z.off.clip ((Z.gap.half.plus R).minus A)}

theorem pressed_sound (hl : Law x) (h : Z.holds x) (hA : A.has F) (hR : R.has (F-x.dr)) :
    (pressed Z A R).holds x := by
  have h₁ := (h.1.half.plus hR).minus hA
  rw [show x.g/2+(F-x.dr)-F=x.e by linarith only [hl.right]] at h₁
  exact ⟨h.1,h.2.1.clip h₁,h.2.2⟩

/-- What a cut of a canonical optimum knows about its neighbours, for a source interval and
left and right widths that may be larger than those of the box under test. -/
theorem Corner.mono {f f' : ForceFrame} {B B' : Band} (h : Corner G C B f) (hc : D.within C)
    (hl : B'.left.within B.left) (hr : B'.right.within B.right)
    (h₁ : D.within ⟨f'.l,f'.h⟩) (h₂ : B'.gap.within ⟨f'.g,f'.H⟩)
    (h₃ : B'.left.within ⟨f'.L,f'.U⟩) (h₄ : B'.right.within ⟨f'.R,f'.S⟩)
    (hK : f.K ≤ f'.K) (hG : f'.leftGap ≤ f.leftGap) (hR : f'.rightGap ≤ f.rightGap) :
    Corner G D B' f' := by
  refine ⟨h₁,h₂,h₃,h₄,?_,?_⟩
  · intro i hi
    obtain ⟨u,v⟩ := h.previous i hi
    constructor
    · intro hh
      obtain ⟨a,b⟩ := u ⟨(sub_le_sub hc.1 hl.2).trans hh.1,hh.2.trans (sub_le_sub hc.2 hl.1)⟩
      exact ⟨a.trans hK,hG.trans b⟩
    intro hh
    obtain ⟨a,b⟩ := v ⟨(neg_le_neg (sub_le_sub hc.2 hl.1)).trans hh.1,
      hh.2.trans (neg_le_neg (sub_le_sub hc.1 hl.2))⟩
    exact ⟨a.trans hK,hG.trans b⟩
  refine ⟨fun hh => hR.trans (h.next.1 (hh.trans_le hc.2)),fun i hi hh => hR.trans (h.next.2 i hi ?_)⟩
  exact ⟨(add_le_add hc.1 hr.1).trans hh.1,hh.2.trans (add_le_add hc.2 hr.2)⟩

/-- A finite argument that every state in the box `Z` over the source interval `C` lies in `W`. -/
inductive Shrinks (G : Book) (W : Band) : Span → Band → Prop
  | inside {C : Span} {Z : Band} (h : Z.valid W) : Shrinks G W C Z
  | widen {C D : Span} {Z Y : Band} (hc : C.within D) (hz : Z.valid Y) (h : Shrinks G W D Y) :
      Shrinks G W C Z
  | law {C : Span} {Z : Band} (h : Shrinks G W C (lawful Z)) : Shrinks G W C Z
  | near {C : Span} {Z : Band} (l r : Span) (hq : Query G C Z l r) (h : Shrinks G W C (Clip Z l r)) :
      Shrinks G W C Z
  | source {C : Span} {Z : Band} (t : ℝ) (h₁ : Shrinks G W ⟨C.lo,t⟩ Z) (h₂ : Shrinks G W ⟨t,C.hi⟩ Z) :
      Shrinks G W C Z
  | cut {C : Span} {Z : Band} (s : Side) (t : ℝ) (h₁ : Shrinks G W C (Z.below s t))
      (h₂ : Shrinks G W C (Z.above s t)) : Shrinks G W C Z
  | force {C : Span} {Z : Band} (A R : Span) (hA : Stencils G C Z A) (hR : Source G C Z.right R)
      (h : Shrinks G W C (pressed Z A R)) : Shrinks G W C Z
  | tie {C : Span} {Z : Band} (w u : Debit) (B : Span) (hw : Card G C Z w u)
      (hs : IntervalScale Z.gap B (score w u)) (h : Shrinks G W C {Z with off := Z.off.clip B}) :
      Shrinks G W C Z

/-- The contraction lemma. In a box `Z` that shrinks into `W`, every state of a canonical optimum
lies in `W`. The splits cover the whole range, so the force and tie bounds of all its cells enter. -/
theorem Shrinks.sound (hG : Actual (hit G)) (h : Shrinks G W C Z) :
    Actual (fun x => C.has x.c → Z.holds x → W.holds x) := by
  intro T ht a p q hw ha hp hq hn hm hc hz
  have ho := orientations_of_passages all_passages103
  obtain ⟨_,hneigh,hu,hf⟩ := track146 hG ht hw ha hp hq hn hm
  have hlaw := Sweep.law T a p q
  induction h with
  | inside h => exact hz.enlarge h
  | widen hc' hz' _ ih => exact ih (hc.enlarge hc') (hz.enlarge hz')
  | law _ ih => exact ih hc (lawful_sound hlaw hz)
  | near l r hq' _ ih =>
    obtain ⟨hl,hr⟩ := hq'.read hneigh hc hz hu hf.front
    exact ih hc (spacing hneigh hz hl hr)
  | source t _ _ ih₁ ih₂ =>
    rcases le_total (stats T a p q).c t with ht'|ht'
    · exact ih₁ ⟨hc.1,ht'⟩ hz
    exact ih₂ ⟨ht',hc.2⟩ hz
  | cut s t _ _ ih₁ ih₂ =>
    rcases hz.split s t with h|h
    · exact ih₁ hc h
    exact ih₂ hc h
  | force A R hA hR _ ih =>
    have h₁ := hA.paid ht ho canonical_main later132 hw ha hp hq hn hm hG hc hz
    have h₂ := hR.sound hf hc hz.2.2.2.2.2
    exact ih hc (pressed_sound hlaw hz h₁ h₂)
  | tie w u B hw' hs _ ih =>
    obtain ⟨h₁,h₂⟩ := hw'.paid ht ho canonical_main later132 hw ha hp hq hn hm hG hc hz
    have h₃ := tie_bounds ht ho canonical_main later132 hw ha hp hq hn hm h₁ h₂ hz.1 hs
    exact ih hc ⟨hz.1,hz.2.1.clip h₃,hz.2.2⟩

/-- A box that shrinks into an empty box holds no state of any canonical optimum. -/
theorem Shrinks.void (hG : Actual (hit G)) (h : Shrinks G W C Z) (hW : ¬ W.live) : Void C Z :=
  fun T ht a p q hw ha hp hq hn hm hc hz =>
    hW (h.sound hG T ht a p q hw ha hp hq hn hm hc hz).live

/-! ### The sweep -/

/-- A finite list of steps. In one step every row is contracted against the same table. -/
inductive Sweeps : Book → Book → Prop
  | done (G : Book) : Sweeps G G
  | step {G H K : Book} (e : ∀ i < 2760, Shrinks G (H i) (sourceCell i) (G i)) (h : Sweeps H K) :
      Sweeps G K

theorem hit_step (hG : Actual (hit G)) (e : ∀ i < 2760, Shrinks G (H i) (sourceCell i) (G i)) :
    Actual (hit H) :=
  hG.exclude fun i hi T ht a p q hw ha hp hq hn hm hc hx hz =>
    hz ((e i hi).sound hG T ht a p q hw ha hp hq hn hm hc hx)

theorem hit_loosen (e : ∀ i < 2760, (G i).valid (H i)) (h : Actual (hit G)) : Actual (hit H) := by
  intro T ht a p q hw ha hp hq hn hm
  obtain ⟨i,hi,hc,hx⟩ := h T ht a p q hw ha hp hq hn hm
  exact ⟨i,hi,hc,hx.enlarge (e i hi)⟩

theorem Sweeps.sound (h : Sweeps G H) (hG : Actual (hit G)) : Actual (hit H) := by
  induction h with
  | done => exact hG
  | step e _ ih => exact ih (hit_step hG e)

theorem Sweeps.trans {K : Book} (h : Sweeps G H) (h' : Sweeps H K) : Sweeps G K := by
  induction h with
  | done => exact h'
  | step e _ ih => exact .step e (ih h')

/-- The table before the first step: `initialData` of the light route. -/
theorem initial_hit : Actual (hit initial) := by
  intro T ht a p q hw ha hp hq hn hm
  obtain ⟨h₁,h₂,d,hd,_⟩ := seed146 T ht a p q hw ha hp hq hn hm
  exact ⟨d.row,hd.1.1,hd.row,hd.initial h₁ h₂⟩

theorem light_table (h : Sweeps initial H) : Actual (hit H) := h.sound initial_hit

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end
