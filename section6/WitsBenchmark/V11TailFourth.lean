/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V11CostTransfer_T
public import WitsBenchmark.PracHeight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V11
open Dual Parameters Search
set_option maxHeartbeats 1600000
set_option maxRecDepth 3600
variable {p : Parameters} {K a b c x y z : ℝ} {Q T L U A B h g F : ℝ → ℝ} {I : Set ℝ}
namespace Swap
open Transfer Reference
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U V : Ω → ℝ} {f g : Ω → ℝ → ℝ} {r s t u v w d : ℝ}
open TableBound

theorem tail_milles (r : ℝ) : r*TableBound.Q r ≤ bell r := by
  rw [← moment_tail,TableBound.Q,mul_comm,← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on (integrable_const _) Remote.centered_noise.1.integrableOn measurableSet_Ici
  intro x hx
  exact hx

theorem tail_formula (r : ℝ) :
    (∫ z in Ioi r, z^4*bell z) = (r^3+3*r)*bell r + 3*TableBound.Q r := by
  have h2 (x : ℝ) : HasDerivAt (fun z => -((z^3+3*z)*bell z)) ((x^4-3)*bell x) x := by
    have he : bell = fun t => unitFactor * W t 0 := funext (normalize 0)
    rw [he]
    refine HasDerivAt.congr_deriv (((((hasDerivAt_id' x).fun_pow 3).fun_add ((hasDerivAt_id' x).const_mul 3)).fun_mul
      ((WD x 0).const_mul unitFactor)).fun_neg) (Eq.symm ?_)
    ring
  have hf : Integrable (fun z => -((z^3+3*z)*bell z)) := by
    apply ((normal_int 3).add ((normal_int 1).const_mul 3)).neg.congr
    filter_upwards with z
    simp only [bell,Pi.add_apply,Pi.neg_apply]
    ring
  have h3 : Integrable (fun z => 3*bell z) := (integrable_gaussianPDFReal 0 1).const_mul _
  have hi : Integrable (fun z => (z^4-3)*bell z) := by
    simp_rw [sub_mul]
    exact (normal_int 4).sub h3
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := r)
    (fun x _ => h2 x) hi.integrableOn hf.integrableOn
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := r) (fun x _ => h2 x) hi.integrableOn ht
  have h4 : IntegrableOn (fun z => z^4*bell z) (Ioi r) := (normal_int 4).integrableOn
  have hq : (∫ z in Ioi r, bell z) = TableBound.Q r := by
    rw [← integral_Ici_eq_integral_Ioi]
    simpa only [bell,sub_zero] using (Resolution.tail_integral r 0).2
  simp_rw [sub_mul] at he
  rw [integral_sub h4 h3.integrableOn,integral_const_mul,hq] at he
  linarith

theorem fourth_tail (hr : 0 < r) :
    (∫ z, high r z ∂noise) ≤ 2*bell r*(r^3+3*r+3/r) := by
  let F := (Ioi r).indicator (fun z => z^4*bell z)
  have hi : Integrable F := (normal_int 4).indicator measurableSet_Ioi
  have hj : Integrable (fun z => F (-z)) :=
    ((Measure.measurePreserving_neg volume).integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : (∫ z, high r z ∂noise) = ∫ z, F z + F (-z) := by
    rw [noise,integral_gaussianReal_eq_integral_smul one_ne_zero]
    apply integral_congr_ae
    filter_upwards with z
    change bell z • high r z = _
    simp only [smul_eq_mul,high,outside,F,indicator,mem_setOf,mem_Ioi,bell_neg,
      Even.neg_pow (by decide : Even 4)]
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h,if_neg (by linarith : ¬r < -z)]
      split <;> ring
    rw [abs_of_nonpos h,if_neg (by linarith : ¬r < z)]
    split <;> ring
  have hh : (∫ z, F z) = (r^3+3*r)*bell r + 3*TableBound.Q r := by
    unfold F
    rw [integral_indicator measurableSet_Ioi,tail_formula]
  rw [he,integral_add hi hj,integral_neg_eq_self _ volume,hh]
  apply le_of_mul_le_mul_left _ hr
  field_simp
  linarith [tail_milles r]
end Swap

end Wits.Gaussian.V11
