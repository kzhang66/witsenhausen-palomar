/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCellPair

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem quotient_meas (d q : ℝ) : Measurable (quotient d q) := by
  have hl := ladder_meas
  unfold quotient penalty likelihood
  fun_prop

theorem part_meas (d q : ℝ) : Measurable (part d q) :=
  (quotient_meas d q).mul (measurable_gaussianPDFReal ..)

theorem part_nn (hp : 0 < penalty d q z) : 0 ≤ part d q z :=
  mul_nonneg (div_nonneg (sq_nonneg _) hp.le) (gaussianPDFReal_nonneg ..)

theorem paired_meas (d q : ℝ) : Measurable (paired d q) :=
  (part_meas d q).add ((part_meas d q).comp measurable_id.neg)

structure Column (d q x y c : ℝ) : Prop where
  pos : ∀ z ∈ Ico x y, 0 < penalty d q z ∧ 0 < penalty d q (-z)
  int : IntegrableOn (paired d q) (Ico x y)
  cap : (∫ z in Ico x y, paired d q z) ≤ c

theorem column_of (hx : x ≤ y) (he : ∀ z ∈ Ico x y,
    0 < penalty d q z ∧ 0 < penalty d q (-z) ∧ paired d q z ≤ c) :
    Column d q x y ((y-x)*c) := by
  have hi : IntegrableOn (fun _ => c) (Ico x y) volume := integrableOn_const (ne_of_lt (measure_Ico_lt_top))
  have hf : IntegrableOn (paired d q) (Ico x y) := by
    apply hi.mono' (paired_meas d q).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
    obtain ⟨h1,h2,h3⟩ := he z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ paired d q z from add_nonneg (part_nn h1) (part_nn h2))]
    exact h3
  refine ⟨fun z hz => ⟨(he z hz).1,(he z hz).2.1⟩,hf,?_⟩
  refine le_trans (setIntegral_mono_on hf hi measurableSet_Ico (fun z hz => (he z hz).2.2)) ?_
  rw [setIntegral_const,Real.volume_real_Ico_of_le hx,smul_eq_mul]

theorem Column.join (hx : x ≤ y) (hy : y ≤ z) (h1 : Column d q x y a) (h2 : Column d q y z b) :
    Column d q x z (a+b) := by
  have hd : Disjoint (Ico x y) (Ico y z) :=
    disjoint_left.mpr fun _ hu hv => (not_lt_of_ge hv.1) hu.2
  constructor
  · rw [← Ico_union_Ico_eq_Ico hx hy]
    exact fun z hz => hz.elim (h1.pos z) (h2.pos z)
  · rw [← Ico_union_Ico_eq_Ico hx hy]
    exact h1.int.union h2.int
  rw [← Ico_union_Ico_eq_Ico hx hy,setIntegral_union hd measurableSet_Ico h1.int h2.int]
  exact add_le_add h1.cap h2.cap

end Wits.Gaussian.Local.Low.GridBound
