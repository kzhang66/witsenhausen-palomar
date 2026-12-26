/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracSpan

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

variable {b w : ℝ}

theorem central_for_pair (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (hc' : Center (R h) b) (hr' : R h b < 0.16) (hl : 6.193 ≤ b-a) (hs : b-a ≤ 7.222) :
    SingleSwitch (R h) a b := by
  have hf := forced hc hm hb hg
  have hk : (0:ℝ) < 0.04 := by norm_num
  have hex (x : ℝ) : ∃ u, Opt 0.04 (R h) x u := by
    obtain ⟨u,h1⟩ := last_exists hk hf.diff.continuous (R_nn h) x
    exact ⟨u,h1.1⟩
  have hside : ∀ x ∈ Icc a b, ∀ u, Opt 0.04 (R h) x u →
      u ∈ basin (R h) a ∨ u ∈ basin (R h) b :=
    fun _ hx _ => pick_side hc hm hb hg ha hr hc' hr' hs hx
  obtain ⟨z,hz,u,hu,w,hw,ho,ho'⟩ := cross_exists hf ha hc' hl
    (wins hc hm hb hg ha hr) (wins hc hm hb hg hc' hr') hex hside
  have hlt := (side_cut hf ha hc' hl hu hw).1
  obtain ⟨h1,h2⟩ := exact_width hf ha hc' hr hr' hl hs hz hu hw ho ho'
  have left (y : ℝ) (hy : y ∈ Ico a z) : OneSide (R h) a y := by
    apply one_of_all hf (hex y)
    intro v hv
    exact (hside y ⟨hy.1,hy.2.le.trans hz.2⟩ v hv).resolve_right
      (fun h => (not_lt.mpr (ordered hk hy.2 hv ho)) (side_cut hf ha hc' hl hu h).1)
  have right (y : ℝ) (hy : y ∈ Ioc z b) : OneSide (R h) b y := by
    apply one_of_all hf (hex y)
    intro v hv
    exact (hside y ⟨hz.1.trans hy.1.le,hy.2⟩ v hv).resolve_left
      (fun h => (not_lt.mpr (ordered hk hy.1 ho' hv)) (side_cut hf ha hc' hl h hw).1)
  refine ⟨hside,z,hz,h1,h2,⟨u,hu,w,hw,hlt,?_⟩,?_,left,right⟩
  · intro v
    constructor
    · intro hv
      rcases hside z hz v hv with hv'|hv'
      · exact Or.inl (unique_branch hf hv' hu hv ho)
      exact Or.inr (unique_branch hf hv' hw hv ho')
    rintro (rfl|rfl)
    · exact ho
    exact ho'
  intro y hy
  constructor
  · intro ht
    rcases lt_trichotomy y z with h|h|h
    · exact False.elim (no_second (left y ⟨hy.1,h⟩) ht)
    · exact h
    exact False.elim (no_second (right y ⟨h,hy.2⟩) ht)
  rintro rfl
  exact ⟨u,w,hlt,ho,ho'⟩

theorem switch_of_gap_bounds (ht : T ∈ p.canonical)
    (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a < 0.16)
    (hc' : Center (R (p.fit T)) b) (hr' : R (p.fit T) b < 0.16)
    (hl : 6.193 ≤ b-a) (hs : b-a ≤ 7.222) :
    SingleSwitch (R (p.fit T)) a b := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  exact central_for_pair (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv ha hr hc' hr' hl hs

end Wits.Gaussian.Local.Low
