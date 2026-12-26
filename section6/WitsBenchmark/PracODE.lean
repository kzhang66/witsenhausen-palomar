/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInside
public import WitsBenchmark.PracAccount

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

open TableBound Central

theorem reflection {f : ℝ → ℝ} (hm : Measurable f) (hi : Integrable f noise) :
    Integrable (fun x => f (-x)) noise ∧
    (∫ x, f x ∂noise) = (∫ x in Ioi 0, f (-x) ∂noise) + ∫ x in Ioi 0, f x ∂noise := by
  letI : NullSingletonClass noise := ⟨fun y => gaussianReal_absolutelyContinuous 0 one_ne_zero
    (measure_singleton y)⟩
  have hx : noise.map (fun x => -x) = noise := Remote.reflect_map _
  refine ⟨(integrable_map_measure hm.aestronglyMeasurable measurable_neg.aemeasurable).mp
    (by rwa [hx]),?_⟩
  have he : (∫ x in Ioi 0, f (-x) ∂noise) = ∫ x in Iic 0, f x ∂noise := by
    rw [integral_Iic_eq_integral_Iio,← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi]
    have he := Remote.reflect_int 1 (hm.indicator (measurableSet_Iio (a := (0:ℝ))))
    apply Eq.trans _ he
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : 0 < z <;> simp [h]
  have hd : Disjoint (Iic (0:ℝ)) (Ioi 0) := disjoint_left.mpr (fun x h k => (not_lt_of_ge (show x ≤ 0 from h)) k)
  rw [he,← setIntegral_union hd
    measurableSet_Ioi hi.integrableOn hi.integrableOn]
  simp

theorem piece_total (hm : Monotone v) (hc : Continuous v) (hi : Integrable (piece v) noise) :
    0.35040 < t+∫ z, piece v z ∂noise := by
  obtain ⟨hi',he⟩ := reflection (f := piece v) (by unfold piece w;fun_prop) hi
  have hh : (fun z => piece v (-z)) = piece (fun z => -v (-z)) := by
    funext z;unfold piece w;ring
  rw [hh] at hi' he
  have hm' : Monotone (fun z => -v (-z)) := fun _ _ h => neg_le_neg (hm (neg_le_neg h))
  linarith only [he,residual_const,one_side hm hi,one_side hm' hi']

theorem ode (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (a : ℝ) :
    0.35040 < R h a+0.765*deriv (deriv (R h)) a/2 := by
  obtain ⟨hi,he⟩ := second_formula hc hb hg a
  have hj : Integrable (fun z => (a-h (a+z))^2) noise := R_integrable hc hb hg a
  let v := fun z => h (a+z)-a
  have hv : Continuous v := by unfold v;fun_prop
  have hm' : Monotone v := fun _ _ h' => sub_le_sub (hm (add_le_add (le_refl a) h')) (le_refl a)
  have heq : piece v = fun z => ((a-h (a+z))^2+t/2*second h a (a+z))-t := by
    funext z
    unfold piece v w second
    ring
  have hx : Integrable (piece v) noise := by
    rw [heq]
    exact (hj.add (hi.const_mul _)).sub (integrable_const _)
  have ht := piece_total hm' hv hx
  erw [heq,integral_sub (hj.add (hi.const_mul _)) (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_add hj (hi.const_mul _),
    integral_const_mul] at ht
  rw [he.deriv]
  change 0.35040 < (∫ z, (a-h (a+z))^2 ∂noise) + 0.765*_ / 2
  unfold t at ht
  linarith only [ht]

theorem actual_ode (ht : T ∈ p.canonical) (a : ℝ) :
    0.35040 < R (p.fit T) a + 0.765*deriv (deriv (R (p.fit T))) a/2 := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  exact ode (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv a

end Wits.Gaussian.Local.Low
