module

public import WitsBenchmark.Model
public import WitsBenchmark.ClmSharp_S
public import WitsBenchmark.CJPrinted
public import WitsBenchmark.V14RefPrice_T

@[expose] public section

/-! The compared theorems follow from `PriorGeometryAndRows`, the localization of the branches of every
optimal signal. This module does not depend on how that localization is proved. -/

open MeasureTheory ProbabilityTheory Set Filter Topology

set_option autoImplicit false

noncomputable section

namespace Witsenhausen.Benchmark

open Wits.Gaussian Wits.Gaussian.Parameters Wits.Gaussian.Reference
open Wits.Gaussian.V14 Wits.Gaussian.V14.Inward Wits.Gaussian.V14.Inward.Jumps

/-! ### The compared theorems -/

theorem benchmark_reference :
    Admissible 5 referenceSignal (fittedReceiver 5 referenceSignal) ∧
    0.16692231009554064768261826809 <
      cost (1 / 5) 5 referenceSignal (fittedReceiver 5 referenceSignal) ∧
    cost (1 / 5) 5 referenceSignal (fittedReceiver 5 referenceSignal) <
      0.16692231009554064768261826810 := by
  rw [reference_cost, signal_eq]
  exact ⟨admissible_iff.mpr (reference_feasible classical), Reference.Rule.Block.Half.eq_6_3⟩

variable (g : PriorGeometryAndRows)
include g

theorem benchmark_cost :
    0 < cost (1 / 5) 5 referenceSignal (fittedReceiver 5 referenceSignal) -
      optimalCost (1 / 5) 5 ∧
    cost (1 / 5) 5 referenceSignal (fittedReceiver 5 referenceSignal) -
      optimalCost (1 / 5) 5 < 9.82e-26 ∧
    0.166922310095540647682618169 < optimalCost (1 / 5) 5 ∧
    optimalCost (1 / 5) 5 < 0.166922310095540647682618269 ∧
    round (optimalCost (1 / 5) 5 * 10 ^ 24) = 166922310095540647682618 := by
  obtain ⟨r, hr, _⟩ := classical.optimum_attained
  obtain ⟨⟨ha, ho, _⟩, _⟩ := classical.in_canonical hr
  obtain ⟨_, h1, h2, _, _, _, _, _, _, _, h3, h4, h5, _⟩ := Claims.sharp_of_prior g _ _ ha ho
  rw [reference_cost, optimal_eq, round_eq]
  exact ⟨h1, h2, h3, h4, h5⟩

theorem benchmark_pair (s h : ℝ → ℝ) (ha : Admissible 5 s h)
    (ho : cost (1 / 5) 5 s h = optimalCost (1 / 5) 5) :
    √(∫ x, (referenceSignal x - s x) ^ 2 ∂source 5) < 1.3e-4 ∧
    √(∫ w, (fittedReceiver 5 referenceSignal (referenceSignal w.1 + w.2) -
      h (s w.1 + w.2)) ^ 2 ∂(source 5).prod noise) < 1.7e-4 ∧
    √(∫ w, (fittedReceiver 5 referenceSignal (referenceSignal w.1 + w.2) -
      h (referenceSignal w.1 + w.2)) ^ 2 ∂(source 5).prod noise) < 1.34e-7 ∧
    Admissible 5 referenceSignal h ∧
    ∃ t ∈ optimalSignals (1 / 5) 5, s =ᵐ[source 5] t := by
  have hs := admissible_iff.mp ha
  have hp : classical.cost s h = classical.optimum := ho.trans optimal_eq
  obtain ⟨_, _, _, h1, _, _, h2, h3, h4, _⟩ := Claims.sharp_of_prior g s h hs hp
  rw [signal_eq]
  simp only [sub_sub_sub_cancel_right] at h1
  exact ⟨h1, lt_trans h3 (by norm_num), h4, admissible_iff.mpr h2, version hs hp⟩

theorem benchmark_jumps (t : ℝ → ℝ) (ht : t ∈ optimalSignals (1 / 5) 5) :
    StrictMono t ∧
    {x ∈ Icc (-49.4) 49.4 | 0 < jump t x}.ncard = 12 ∧
    ∀ e ∈ ({1, -1} : Set ℝ), ∃ r : Fin 6 → ℝ, StrictMono r ∧
      {x ∈ Ioc 0 49.4 | 0 < jump t (e * x)} = range r ∧
      (∀ i, |r i - (jumpDistance i).1| < (jumpDistance i).2 ∧
        |jump t (e * r i) - (jumpHeight i).1| < (jumpHeight i).2) ∧
      StrictMono fun i => jump t (e * r i) := by
  rw [signals_eq] at ht
  obtain ⟨r, a, -⟩ := Printed.jumps_of_canonical g ht
  have hm (s : Bool) (x : ℝ) : mirror s x = (if s then 1 else -1) * x := by
    cases s <;> simp [mirror]
  have hset (s : Bool) : {x ∈ Ioc 0 49.4 | 0 < jump t ((if s then 1 else -1) * x)} = range (r s) := by
    ext x
    rw [← a.all_jumps s x, mem_ofPred_eq, ← hm s x]
    exact ⟨fun h => ⟨jump_pos.mp h.2, h.1⟩, fun h => ⟨h.2, jump_pos.mpr h.1⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨u, -, rfl⟩ := classical.canonical_stream ht
    exact classical.strict_decoded u
  · have hu : {x ∈ Icc (-49.4) 49.4 | 0 < jump t x} =
        range (r true) ∪ (fun x => -x) '' range (r false) := by
      rw [← hset true, ← hset false]
      ext x
      simp only [ite_true, one_mul, Bool.false_eq_true, ite_false, neg_one_mul, mem_union, mem_image,
        mem_ofPred_eq, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases lt_trichotomy x 0 with h | rfl | h
        · exact Or.inr ⟨-x, ⟨⟨by linarith, by linarith⟩, by rwa [neg_neg]⟩, neg_neg x⟩
        · exact absurd (jump_pos.mp h3) a.none_at_zero
        · exact Or.inl ⟨⟨h, h2⟩, h3⟩
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨y, ⟨⟨h1, h2⟩, h3⟩, rfl⟩)
        · exact ⟨⟨by linarith, h2⟩, h3⟩
        · exact ⟨⟨by linarith, by linarith⟩, h3⟩
    have hc (s : Bool) : (range (r s)).ncard = 6 := by
      rw [← image_univ, ncard_image_of_injective _ (a.outwards s).injective, ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have hp (s : Bool) : ∀ x ∈ range (r s), 0 < x := fun x hx => ((a.all_jumps s x).mpr hx).2.1
    have hd : Disjoint (range (r true)) ((fun x => -x) '' range (r false)) := by
      rw [disjoint_left]
      rintro x hx ⟨y, hy, rfl⟩
      have h1 : 0 < -y := hp true _ hx
      linarith [hp false _ hy]
    rw [hu, ncard_union_eq hd (finite_range _) ((finite_range _).image _),
      ncard_image_of_injective _ neg_injective, hc, hc]
  · have key (s : Bool) : ∃ q : Fin 6 → ℝ, StrictMono q ∧
        {x ∈ Ioc 0 49.4 | 0 < jump t ((if s then 1 else -1) * x)} = range q ∧
        (∀ i, |q i - (jumpDistance i).1| < (jumpDistance i).2 ∧
          |jump t ((if s then 1 else -1) * q i) - (jumpHeight i).1| < (jumpHeight i).2) ∧
        StrictMono fun i => jump t ((if s then 1 else -1) * q i) := by
      refine ⟨r s, a.outwards s, hset s, fun i => ?_, ?_⟩
      · rw [← hm s]
        have h1 := a.distances s i
        have h2 := a.heights s i
        fin_cases i
        all_goals exact ⟨h1, h2⟩
      · simp only [← hm s]
        exact a.increasing s
    rintro e (rfl | rfl)
    · exact key true
    · exact key false

omit g in
/-- Theorem 6.1 with the receivers `h_ι` and `h_t`, as printed, is the case `h = h_t` of
`benchmark_pair`. -/
theorem printed_form
    (b : ∀ s h : ℝ → ℝ, Admissible 5 s h → cost (1 / 5) 5 s h = optimalCost (1 / 5) 5 →
      √(∫ x, (referenceSignal x - s x) ^ 2 ∂source 5) < 1.3e-4 ∧
      √(∫ w, (fittedReceiver 5 referenceSignal (referenceSignal w.1 + w.2) -
        h (s w.1 + w.2)) ^ 2 ∂(source 5).prod noise) < 1.7e-4 ∧
      √(∫ w, (fittedReceiver 5 referenceSignal (referenceSignal w.1 + w.2) -
        h (referenceSignal w.1 + w.2)) ^ 2 ∂(source 5).prod noise) < 1.34e-7 ∧
      Admissible 5 referenceSignal h ∧
      ∃ t ∈ optimalSignals (1 / 5) 5, s =ᵐ[source 5] t)
    (t : ℝ → ℝ) (ht : t ∈ optimalSignals (1 / 5) 5) :
    √(∫ x, (referenceSignal x - t x) ^ 2 ∂source 5) < 1.3e-4 ∧
    √(∫ w, (fittedReceiver 5 referenceSignal (referenceSignal w.1 + w.2) -
      fittedReceiver 5 t (t w.1 + w.2)) ^ 2 ∂(source 5).prod noise) < 1.7e-4 ∧
    √(∫ w, (fittedReceiver 5 referenceSignal (referenceSignal w.1 + w.2) -
      fittedReceiver 5 t (referenceSignal w.1 + w.2)) ^ 2 ∂(source 5).prod noise) < 1.34e-7 :=
  have h := b t _ ht.1 ht.2.1
  ⟨h.1, h.2.1, h.2.2.1⟩

end Witsenhausen.Benchmark

end
