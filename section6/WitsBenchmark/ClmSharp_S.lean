/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.JoinSharpRoute_S

@[expose] public section

/-! Consequences of Theorem 6.1. Everything here starts from `PriorGeometryAndRows`, the conclusion
of `geometry_from_tables`, or from `Body S h`, which is the conclusion of `sharp_from_tables` word by word.
E.30 (corollary new:actualtest), the diameter paragraph after Theorem 6.1, and the jump count on the closed interval. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps.Claims
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Trace
open Reach Remote MatrixProof Joint Outer.Debit ClosedGrid
open V13.FixedPath SplitTotals
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option autoImplicit false
set_option Elab.async false
variable {S h S' h' U : ℝ → ℝ} {d : Fin 12 → ℝ}

/-- The conclusion of `sharp_from_tables`. -/
def Body (S h : ℝ → ℝ) : Prop :=
    (∃ U ∈ classical.canonical, S =ᵐ[classical.source] U ∧ (∃ d, ClosedSix U d) ∧
      ∀ s, Set.ncard {x : ℝ | mirror s x ∈ Gain.jumps U ∧ x ∈ Ioc (0:ℝ) 49.4} = 6) ∧
    0 < benchmark - classical.optimum ∧ benchmark - classical.optimum < 9.82e-26 ∧
    rms classical.source (fun x => (I94 x-x)-(S x-x)) < 1.3e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (S w.1+w.2)) < 1.7e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (I94 w.1+w.2)) < 1.34e-7 ∧
    Admissible classical.source I94 h ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) - h (S w.1+w.2)) < 1.32e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) - h (I94 w.1+w.2)) < 1.34e-7 ∧
    classical.act I94 (classical.fit I94) S h < 1.32e-4 ∧
    0.166922310095540647682618169 < classical.optimum ∧
    classical.optimum < 0.166922310095540647682618269 ∧
    ⌊classical.optimum*10^24+1/2⌋ = 166922310095540647682618 ∧
    |classical.optimum-0.166922310095540647682618| < 5e-25

/-- Theorem 6.1 for every optimal pair. -/
def Sharp : Prop := ∀ S h, Admissible classical.source S h → classical.cost S h = classical.optimum → Body S h

theorem sharp_of_prior (g : PriorGeometryAndRows) : Sharp := fun _ _ hs hp =>
  p_all_comparisons sharp_facts sharp_anchor.2
    (Wits.Gaussian.V14.Red.EP.prior_from_rows g) sharp_anchor.1 hs hp

/-! ### E.30 -/

/-- The cost of a fixed measurable signal is the same for every optimal receiver of `S`. -/
theorem cost_receiver {V : ℝ → ℝ} (hv : Measurable V)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    classical.cost V h = classical.cost V (classical.fit S) :=
  same_cost (same_of_ae (μ:=classical.source) hv hs.recv hv
    (fitted_admissible classical.source_moment.1 hs).recv .rfl (arbitrary_receiver hs hp).2.1) _

/-! ### The diameter of the set of optimal pairs -/

/-! ### Exactly twelve jumps on the closed interval -/

/-- Everything about the jumps on `[-49.4,49.4]`: none at 0 and at the two endpoints, six on each side, twelve in all.
`signedCut d s i` is the i-th jump on side `s`, counted from the origin. -/
structure TwelveJumps (U : ℝ → ℝ) (d : Fin 12 → ℝ) : Prop where
  zero : (0:ℝ) ∉ Gain.jumps U
  left_end : (-49.4:ℝ) ∉ Gain.jumps U
  right_end : (49.4:ℝ) ∉ Gain.jumps U
  positive : {x | x ∈ Gain.jumps U ∧ x ∈ Ioc (0:ℝ) 49.4} = range (signedCut d true)
  negative : {x | x ∈ Gain.jumps U ∧ x ∈ Ico (-49.4:ℝ) 0} = range (signedCut d false)
  six_right : Set.ncard {x | x ∈ Gain.jumps U ∧ x ∈ Icc (0:ℝ) 49.4} = 6
  six_left : Set.ncard {x | x ∈ Gain.jumps U ∧ x ∈ Icc (-49.4:ℝ) 0} = 6
  finite : {x | x ∈ Gain.jumps U ∧ x ∈ Icc (-49.4:ℝ) 49.4}.Finite
  twelve : Set.ncard {x | x ∈ Gain.jumps U ∧ x ∈ Icc (-49.4:ℝ) 49.4} = 12

theorem twelve_of_closed (hc : ClosedSix U d) : TwelveJumps U d := by
  obtain ⟨⟨hr,h₀,_⟩,hx⟩ := hc
  have hin (s : Bool) (i : Fin 6) : 0 < location d s i ∧ location d s i < 49.4 :=
    ⟨((hr s).2.2 i).1,((hr s).2.2 i).2.1⟩
  have hedge (s : Bool) : mirror s 49.4 ∉ Gain.jumps U := by
    intro hj
    obtain ⟨i,hi⟩ := (hx s 49.4).mp ⟨hj,by norm_num,le_rfl⟩
    exact (hin s i).2.ne hi
  have hl : (-49.4:ℝ) ∉ Gain.jumps U := hedge false
  have hr' : (49.4:ℝ) ∉ Gain.jumps U := hedge true
  have hp : {x | x ∈ Gain.jumps U ∧ x ∈ Ioc (0:ℝ) 49.4} = range (signedCut d true) := by
    ext x
    exact hx true x
  have hn : {x | x ∈ Gain.jumps U ∧ x ∈ Ico (-49.4:ℝ) 0} = range (signedCut d false) := by
    ext x
    have h := hx false (-x)
    simp only [mirror,Bool.false_eq_true,if_false,neg_neg] at h
    constructor
    · rintro ⟨hj,h₁,h₂⟩
      obtain ⟨i,hi⟩ := h.mp ⟨hj,by linarith only [h₂],by linarith only [h₁]⟩
      exact ⟨i,by simp only [signedCut,mirror,Bool.false_eq_true,if_false,hi,neg_neg]⟩
    rintro ⟨i,hi⟩
    have hi' : location d false i = -x := by
      rw [← hi]
      simp only [signedCut,mirror,Bool.false_eq_true,if_false,neg_neg]
    obtain ⟨hj,h₁,h₂⟩ := h.mpr ⟨i,hi'⟩
    exact ⟨hj,by linarith only [h₂],by linarith only [h₁]⟩
  have hinj (s : Bool) : Function.Injective (signedCut d s) := by
    intro i j hij
    apply (hr s).1.injective
    cases s
    · exact neg_injective hij
    exact hij
  have hcard (s : Bool) : Set.ncard (range (signedCut d s)) = 6 := by
    rw [← Set.image_univ,Set.ncard_image_of_injective _ (hinj s),Set.ncard_univ]
    simp
  have hR : {x | x ∈ Gain.jumps U ∧ x ∈ Icc (0:ℝ) 49.4} = range (signedCut d true) := by
    rw [← hp]
    ext x
    refine ⟨fun h => ⟨h.1,lt_of_le_of_ne h.2.1 ?_,h.2.2⟩,fun h => ⟨h.1,h.2.1.le,h.2.2⟩⟩
    rintro rfl
    exact h₀ h.1
  have hL : {x | x ∈ Gain.jumps U ∧ x ∈ Icc (-49.4:ℝ) 0} = range (signedCut d false) := by
    rw [← hn]
    ext x
    refine ⟨fun h => ⟨h.1,h.2.1,lt_of_le_of_ne h.2.2 ?_⟩,fun h => ⟨h.1,h.2.1,h.2.2.le⟩⟩
    rintro rfl
    exact h₀ h.1
  have hall : {x | x ∈ Gain.jumps U ∧ x ∈ Icc (-49.4:ℝ) 49.4} =
      range (signedCut d false) ∪ range (signedCut d true) := by
    rw [← hL,← hR]
    ext x
    constructor
    · rintro ⟨hj,h₁,h₂⟩
      rcases le_total x 0 with h|h
      · exact Or.inl ⟨hj,h₁,h⟩
      exact Or.inr ⟨hj,h,h₂⟩
    rintro (⟨hj,h₁,h₂⟩|⟨hj,h₁,h₂⟩)
    · exact ⟨hj,h₁,h₂.trans (by norm_num)⟩
    exact ⟨hj,le_trans (by norm_num) h₁,h₂⟩
  have hdis : Disjoint (range (signedCut d false)) (range (signedCut d true)) := by
    rw [← hp,← hn,Set.disjoint_left]
    rintro x ⟨_,_,h₁⟩ ⟨_,h₂,_⟩
    exact lt_asymm h₁ h₂
  refine ⟨h₀,hl,hr',hp,hn,by rw [hR,hcard],by rw [hL,hcard],?_,?_⟩
  · rw [hall]
    exact (finite_range _).union (finite_range _)
  rw [hall,Set.ncard_union_eq hdis (finite_range _) (finite_range _),hcard,hcard]

/-- Every optimal signal has exactly one right-continuous canonical representative, and it has exactly twelve jumps on
the closed interval, six on each side of 0, none at 0 and none at the endpoints. -/
theorem twelve_from_sharp (g : Sharp)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    ∃! U, (U ∈ classical.canonical ∧ S =ᵐ[classical.source] U) ∧ ∃ d, ClosedSix U d ∧ TwelveJumps U d := by
  obtain ⟨⟨U,hu,he,⟨d,hd⟩,_⟩,_⟩ := g _ _ hs hp
  refine ⟨U,⟨⟨hu,he⟩,d,hd,twelve_of_closed hd⟩,?_⟩
  rintro V ⟨⟨hv,he'⟩,_⟩
  exact canonical_identical hv hu (he'.symm.trans he)

/-- The same for each canonical signal itself. -/
theorem twelve_canonical (g : Sharp) (hu : U ∈ classical.canonical) :
    ∃ d, ClosedSix U d ∧ TwelveJumps U d := by
  obtain ⟨V,⟨⟨hv,he⟩,d,hd⟩,_⟩ := twelve_from_sharp g hu.1 hu.2.1
  rw [canonical_identical hu hv he]
  exact ⟨d,hd⟩

theorem twelve_from_prior (g : PriorGeometryAndRows)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    ∃! U, (U ∈ classical.canonical ∧ S =ᵐ[classical.source] U) ∧ ∃ d, ClosedSix U d ∧ TwelveJumps U d :=
  twelve_from_sharp (sharp_of_prior g) hs hp

end Wits.Gaussian.V14.Inward.Jumps.Claims
end

