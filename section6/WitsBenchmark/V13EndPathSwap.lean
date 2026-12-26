/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathPairBound

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem pair_fubini (h : Data μ U V M) (a : ℝ) :
    Integrable (Function.uncurry (measurePair μ U V a)) (volume.prod (μ.prod μ)) := by
  obtain ⟨B,hB⟩ := pair_major h a
  have hi := (gaussian_growth 4).const_mul B
  have hj : Integrable (fun _ => (1:ℝ)) (μ.prod μ) := integrable_const _
  have hx : Measurable (current U V a) := h.first.add (measurable_const.mul h.second)
  have hm := (observation_cont h a).1.measurable
  have hv := h.second
  have hc : Measurable (Function.uncurry (measurePair μ U V a)) := by
    unfold Function.uncurry measurePair w Wits.Variation.P gauss
    fun_prop
  refine (hi.mul_prod hj).mono' hc.aestronglyMeasurable ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=(volume:Measure ℝ))
    (ν:=μ.prod μ)).ae hB] with p hp
  simpa only [mul_one] using! hp p.1

theorem from_posterior (h : Data μ U V M) (a y : ℝ) :
    mass μ U V a y * triple (expect μ U V a y) pairTest =
      ∫ x, ∫ z, measurePair μ U V a y (x,z) ∂μ ∂μ := by
  let L := expect μ U V a y
  have he (p q : ℝ × ℝ) : L (pairTest p q) =
      Wits.Variation.P p.1 q.1*(p.2-q.2)^2 :=
    (law h a y).const _
  rw [triple]
  simp_rw [show ∀ p q, expect μ U V a y (pairTest p q) = _ from he]
  rw [mon_weighted h a y,raw,avg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [L,expect,raw,avg]
  rw [←integral_div,←integral_mul_const]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [measurePair,w,current,bell,position,div_eq_mul_inv]
  ring

theorem reduce_pairs (h : Data μ U V M) (a : ℝ)
    (hs : ∀ᵐ p ∂μ.prod μ,
      let u := current U V a p.1
      let v := current U V a p.2
      0 ≤ ∫ y, w μ U V a u v y * Wits.Variation.P (y-u) (y-v)) :
    0 ≤ deriv (deriv (mmse μ U V)) a := by
  have hi := pair_fubini h a
  apply pair_enough h
  have he : (∫ y, mass μ U V a y * triple (expect μ U V a y) pairTest) =
      ∫ y, ∫ p, measurePair μ U V a y p ∂μ.prod μ := by
    apply integral_congr_ae
    filter_upwards [hi.prod_right_ae] with y hy
    exact (from_posterior h a y).trans (integral_prod _ hy).symm
  rw [he,integral_integral_swap hi]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hs] with p hp
  simp only [measurePair,integral_mul_const]
  exact mul_nonneg hp (sq_nonneg _)

end Wits.Gaussian.V13.FixedPath
