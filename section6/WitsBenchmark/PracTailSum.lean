/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBeyond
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

open TableBound

theorem tail_sum (hd : 0 < d) (hb : d ≤ 1) (hq : q ≤ 3.2) :
    IntegrableOn (paired d q) (Ici 6) ∧ (∫ z in Ici 6, paired d q z) ≤ 0.00014 := by
  have h1 := Resolution.tail_integral 6 0
  have h2 := Resolution.tail_integral 6 d
  have h3 := Resolution.tail_integral 6 (-d)
  let f := fun z => 30*(2*bell z+gaussianPDFReal d 1 z+gaussianPDFReal (-d) 1 z)
  have hi : IntegrableOn f (Ici 6) := (((h1.1.const_mul 2).add h2.1).add h3.1).const_mul 30
  have hf : IntegrableOn (paired d q) (Ici 6) := by
    apply hi.mono' (paired_meas d q).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
    obtain ⟨hp,hn,hu⟩ := tail_point hd hb hq (mem_Ici.mp hz)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ paired d q z from
      add_nonneg (part_nn hp) (part_nn hn))]
    exact hu
  refine ⟨hf,le_trans (setIntegral_mono_on hf hi measurableSet_Ici
    (fun z hz => (tail_point hd hb hq (mem_Ici.mp hz)).2.2)) ?_⟩
  unfold f bell
  erw [integral_const_mul,integral_add ((h1.1.const_mul 2).add h2.1) h3.1,
    integral_add (h1.1.const_mul 2) h2.1,integral_const_mul,h1.2,h2.2,h3.2,sub_zero]
  linarith only [tail_cap6,tail_cap5 (by linarith : 5 ≤ 6-d),tail_cap5 (by linarith : 5 ≤ 6- -d)]

end Wits.Gaussian.Local.Low.GridBound
