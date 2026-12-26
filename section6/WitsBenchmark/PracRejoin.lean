/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracColumns

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem join_line (hp : ∀ z : ℝ, 0 < penalty d q z)
    (hi : IntegrableOn (paired d q) (Ici 0)) :
    Integrable (quotient d q) noise ∧
    (∫ z, quotient d q z ∂noise) = ∫ z in Ici 0, paired d q z := by
  have hm := part_meas d q
  have h1 : IntegrableOn (part d q) (Ici 0) := by
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (part_nn (hp z))]
    exact le_add_of_nonneg_right (part_nn (hp _))
  have h2 : IntegrableOn (fun z => part d q (-z)) (Ici 0) := by
    apply hi.mono' (hm.comp measurable_id.neg).aestronglyMeasurable
    filter_upwards with z
    change ‖part d q (-z)‖ ≤ paired d q z
    rw [Real.norm_eq_abs,abs_of_nonneg (part_nn (hp _))]
    exact le_add_of_nonneg_left (part_nn (hp _))
  have he : (fun z => (Ici (0:ℝ)).indicator (fun x => part d q (-x)) (-z)) =
      (Iic 0).indicator (part d q) := by
    ext z
    simp [indicator]
  have h3 : IntegrableOn (part d q) (Iic 0) := by
    rw [← integrable_indicator_iff measurableSet_Iic,← he]
    have hm' : Measurable (fun z => part d q (-z)) := hm.comp measurable_id.neg
    apply (integrable_map_measure (hm'.indicator measurableSet_Ici).aestronglyMeasurable
      measurable_neg.aemeasurable).mp
    rw [(Measure.measurePreserving_neg volume).map_eq]
    exact h2.integrable_indicator measurableSet_Ici
  have h4 : IntegrableOn (part d q) (Ioi 0) := h1.mono_set Ioi_subset_Ici_self
  rw [(Resolution.unit_pdf _).1,(Resolution.unit_pdf _).2]
  change Integrable (part d q) ∧ (∫ z, part d q z) = _
  refine ⟨integrableOn_univ.mp (by simpa using h3.union h4),?_⟩
  have hj : (∫ z in Ici 0, part d q (-z)) = ∫ z in Iic 0, part d q z := by
    rw [← integral_indicator measurableSet_Iic,← he,integral_neg_eq_self _ volume,integral_indicator measurableSet_Ici]
  unfold paired
  rw [integral_add h1 h2,hj,integral_Ici_eq_integral_Ioi,add_comm,
    ← setIntegral_union (disjoint_left.mpr fun _ hx hy => not_lt_of_ge (mem_Iic.mp hx) (mem_Ioi.mp hy))
      measurableSet_Ioi h3 h4]
  simp

end Wits.Gaussian.Local.Low.GridBound
