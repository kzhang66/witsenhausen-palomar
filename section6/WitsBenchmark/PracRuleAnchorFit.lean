/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleRounded
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Parameters
def coreD : Set ℝ := Icc (-49.4) 49.4
def coreLaw := ProbabilityTheory.cond classical.source coreD
def coreFit := post (coreLaw.map anchorSignal)
def corePrice (f : ℝ → ℝ) :=
  ∫ x in coreD, row 0.04 (R f) x (anchorSignal x) ∂classical.source

theorem core_pos : classical.source coreD ≠ 0 := by
  intro h
  have e := gaussianReal_absolutelyContinuous' 0 classical.Vpos h
  simp [coreD,Real.volume_Icc] at e
  norm_num at e

theorem core_prob : IsProbabilityMeasure coreLaw := cond_isProbabilityMeasure core_pos

theorem core_moment : Integrable (fun x => x^2) coreLaw :=
  Packet.cond_integrable core_pos classical.source_moment.1

theorem core_receiver : Receiver coreFit := by
  haveI := core_prob
  let ν := coreLaw.map anchorSignal
  have hm : Measurable anchorSignal := choose_meas _ _
  haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have h : ∀ᵐ v ∂ν, |v| ≤ 65 := by
    apply (ae_map_iff hm.aemeasurable (measurableSet_le measurable_id.abs measurable_const)).mpr
    exact .of_forall anchor_abs
  refine ⟨(post_cont ν).measurable,fun y => ?_⟩
  change |post ν y| ≤ 65
  rw [post,abs_div,abs_of_pos (Zpos ν y),div_le_iff₀ (Zpos ν y),Z,← integral_const_mul,M]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono_ae (Mint ν y).abs ((Zint ν y).const_mul _)
  filter_upwards [h] with v hv
  rw [abs_mul,abs_of_pos (Wpos y v)]
  exact mul_le_mul_of_nonneg_right hv (Wpos _ _).le

theorem core_admissible (hf : Receiver f) : Admissible coreLaw anchorSignal f := by
  haveI := core_prob
  have hm : Measurable anchorSignal := choose_meas _ _
  have ha := bounded_policy hm anchor_abs hf
  refine ⟨hm,hf.1,Packet.cond_integrable core_pos ha.effort,?_⟩
  have hm' := hf.1
  refine (integrable_const (((65:ℝ)+65)^2)).mono' ?_ (.of_forall fun z => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold squareErr
    fun_prop
  rw [squareErr,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have hh := (abs_sub _ _).trans (add_le_add (anchor_abs z.1) (hf.2 (anchorSignal z.1+z.2)))
  simpa using pow_le_pow_left₀ (abs_nonneg _) hh 2

end Wits.Gaussian.Reference.Rule
