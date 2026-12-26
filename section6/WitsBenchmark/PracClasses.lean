/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCenters
public import WitsBenchmark.PracHigh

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

theorem separation (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : Center (R h) a) (hu : Center (R h) u) (hne : u ≠ a) :
    3.55 < |u-a| ∧ (R h a < 0.16 → 4 < |u-a|) ∧
    (R h a < 0.16 → R h u < 0.16 → 4.6 < |u-a|) := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩,h5,h6⟩ := equal_edges
  have hh : 1.9 ≤ |u-a| := by
    linarith only [(forced hc hm hb hg).gap ha hu hne,reach_bounds.1]
  have h0 : 3.55 < |u-a| := by
    apply lt_of_not_ge;intro hbad
    have hv := equal_cost (u := u) (a := a) hc hb hg h1 h2 (by norm_num) (by norm_num) hh hbad
    linarith only [hv,ha.1,hu.1]
  refine ⟨h0,?_,?_⟩
  · intro h
    apply lt_of_not_ge;intro hx
    have hv := equal_cost (u := u) (a := a) hc hb hg h3 h4 (by norm_num) (by norm_num) h0.le hx
    linarith only [hv,h,hu.1]
  intro h h'
  apply lt_of_not_ge;intro hx
  have hv := equal_cost (u := u) (a := a) hc hb hg h5 h6 (by norm_num) (by norm_num) h0.le hx
  linarith only [hv,h,h']

theorem actual_centers (ht : T ∈ p.canonical) :
    let f := R (p.fit T)
    (∀ x, f x < 0.35 → ∃! a, a ∈ basin f x ∧ Center f a) ∧
    (∀ a, Center f a → StrictConvexOn ℝ (basin f a) f ∧
      ∀ x ∈ basin f a, |x-a| < 0.972 ∧ f a+(0.35-f a)*(|x-a|/0.972)^2 ≤ f x) ∧
    ∀ a u, Center f a → Center f u → u ≠ a →
      3.55 < |u-a| ∧ (f a < 0.16 → 4 < |u-a|) ∧
      (f a < 0.16 → f u < 0.16 → 4.6 < |u-a|) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hf := actual ht
  exact ⟨fun _ hx => hf.unique hx,fun a ha => ⟨hf.strict a,fun _ hx =>
    ⟨(hf.radius ha hx).trans reach_bounds.2,hf.increase ha hx⟩⟩,
    fun _ _ => separation (post_cont _) (post_mono _) (by have := p.hs;positivity)
      (Remote.canonical_policy ht).recv⟩

theorem basin_edge (hf : Forced (R h)) (ha : Center (R h) a)
    (hu : u ∈ basin (R h) a) (hl : 0.96 ≤ |u-a|) (hw : W ≤ 0.16) (x : ℝ) :
    target W |x-a| ≤ R h u+0.04*(x-u)^2 := by
  have hd := ((hf.radius ha hu).trans reach_bounds.2).le
  apply aim
  apply corner (abs_nonneg _) hd (le_refl _) (by norm_num) hw
  have h1 : 0 ≤ R h a := integral_nonneg fun _ => sq_nonneg _
  have h2 : (0.96/0.972:ℝ)^2 ≤ (|u-a|/0.972)^2 :=
    pow_le_pow_left₀ (by norm_num) (div_le_div_of_nonneg_right hl (by norm_num)) 2
  linarith only [hf.increase ha hu,h1,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ha.1.le)]

end Wits.Gaussian.Local.Low
