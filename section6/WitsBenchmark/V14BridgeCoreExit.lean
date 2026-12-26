/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeInward
public import WitsBenchmark.V14BridgeV14RowCurvature
public import Wits.StateModulus
public import Wits.RemoteReflect

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference ClassicalBounds Remote
set_option maxHeartbeats 3300000
set_option maxRecDepth 6000
variable {T h : ℝ → ℝ} {c u r v z : ℝ}

/-- Each ray may have its own outward receiver. This predicate also applies
    to the reflected representative at a discontinuity. -/
structure Best (T h : ℝ → ℝ) : Prop where
  selected : ∀ x, Opt 0.04 (R h) x (T x)
  cont : Continuous h
  growth : ∀ y, |h y| ≤ 2*|y|+8

theorem best_of_canonical (ht : T ∈ classical.canonical) : Best T (classical.fit T) :=
  ⟨fun x => by simpa only [show classical.k^2 = 0.04 by norm_num [classical]] using minimum ht x,
    fit_cont ht, fun y => (posterior ht y).2.2.2⟩

theorem Best.flip (ht : Best T h) : Best (flipLaw T) (flipLaw h) := by
  refine ⟨?_,by have hh := ht.cont; unfold flipLaw; fun_prop,?_⟩
  · intro x w
    have he := ht.selected (-x) (-w)
    rw [row,row,reflect_risk ht.cont.measurable,reflect_risk ht.cont.measurable,flipLaw,neg_neg]
    unfold row at he
    convert he using 1 <;> ring
  · intro y
    simpa only [flipLaw,abs_neg] using ht.growth (-y)

/-- Initial information on a terminal branch, including the large gap
    alternative. No rule excluding a seventh switch is assumed. -/
structure Start (T : ℝ → ℝ) (c u : ℝ) : Prop where
  near : c ∈ Icc (40.34:ℝ) 40.40
  anchor : u ∈ Icc (44.49:ℝ) 44.66
  lower : ∀ x ∈ Ioo c 49.4, u ≤ T x
  gap : ∀ x ∈ Ioo c 49.4, T x ≤ u+0.50 ∨ u+5.50 < T x
  early : ∀ x ∈ Ioo c 48.5, T x ≤ u+0.50

structure Exit (T h : ℝ → ℝ) (c u r v : ℝ) : Prop where
  where_at : r ∈ Ico (48.5:ℝ) 49.4
  high : u+5.50 ≤ v
  best : Opt 0.04 (R h) r v
  before : ∀ x ∈ Ioo c r, T x ∈ Icc u (u+0.50)
  after : ∀ x, r < x → v ≤ T x

theorem Start.alternative (hs : Start T c u) (hb : Best T h) :
    (∀ x ∈ Ioo c 49.4, T x ∈ Icc u (u+0.50)) ∨
    ∃ r v, Exit T h c u r v := by
  by_cases hall : ∀ x ∈ Ioo c 49.4, T x ≤ u+0.50
  · exact Or.inl (fun x hx => ⟨hs.lower _ hx, hall _ hx⟩)
  push_neg at hall
  obtain ⟨w,hw,hu⟩ := hall
  let S := {x | x ∈ Ioo c 49.4 ∧ u+0.50 < T x}
  have hne : S.Nonempty := ⟨w,hw,hu⟩
  have hlow (x) (hx : x ∈ S) : (48.5:ℝ) ≤ x := by
    by_contra! hl
    exact (not_lt_of_ge (hs.early x ⟨hx.1.1,hl⟩)) hx.2
  have hbd : BddBelow S := ⟨48.5,fun x hx => hlow x hx⟩
  let r := sInf S
  have hr : r ∈ Ico (48.5:ℝ) 49.4 :=
    ⟨le_csInf hne hlow,(csInf_le hbd (show w ∈ S from ⟨hw,hu⟩)).trans_lt hw.2⟩
  let v := sInf (T '' Ioi r)
  have hbest : Opt 0.04 (R h) r v :=
    (right_choice (by norm_num : (0:ℝ) < 0.04)
      (R_cont hb.cont (by norm_num) hb.growth) hb.selected r).1
  refine Or.inr ⟨r,v,hr,?_,hbest,?_,fun x hx =>
    ordered (by norm_num) hx hbest (hb.selected x)⟩
  · apply le_csInf (nonempty_Ioi.image T)
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,hxy⟩ := exists_lt_of_csInf_lt hne (show sInf S < y from hy)
    have hh := (hs.gap x hx.1).resolve_left (not_le_of_gt hx.2)
    exact hh.le.trans (ordered (by norm_num) hxy (hb.selected x) (hb.selected y))
  · intro x hx
    have hx' : x ∈ Ioo c 49.4 := ⟨hx.1,hx.2.trans hr.2⟩
    refine ⟨hs.lower _ hx',le_of_not_gt fun bad => ?_⟩
    exact not_le_of_gt hx.2 (csInf_le hbd (show x ∈ S from ⟨hx',bad⟩))

end Wits.Gaussian.V14.Inward.Reach
