/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleAnchorFit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Parameters

theorem core_formula (hf : Receiver f) : aggregate priceCell cellsD f = corePrice f := by
  have hd : MeasurableSet coreD := measurableSet_Icc
  rw [anchor_integral hf,intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
  change (∫ x in coreD, payAt anchorSignal f x) = _
  rw [corePrice,← integral_indicator hd,← integral_indicator hd,
    source,integral_gaussianReal_eq_integral_smul classical.Vpos]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ coreD
  · simp only [indicator_of_mem hx,gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),
      smul_eq_mul]
    rfl
  simp [hx]

theorem core_j (ha : Admissible coreLaw anchorSignal f) :
    corePrice f = classical.source.real coreD * J coreLaw 0.04 anchorSignal f := by
  haveI := core_prob
  have hn := (ENNReal.toReal_pos core_pos (measure_ne_top _ _)).ne'
  rw [J_row ha,coreLaw,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,
    smul_eq_mul,Measure.real,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  rfl

theorem core_minimal (ha : Admissible coreLaw anchorSignal f) : corePrice coreFit ≤ corePrice f := by
  haveI := core_prob
  rw [core_j (core_admissible core_receiver),core_j ha]
  exact mul_le_mul_of_nonneg_left (refit core_moment ha _) ENNReal.toReal_nonneg

theorem central_attained : centralOpt = corePrice coreFit := by
  apply le_antisymm
  · rw [← core_formula core_receiver]
    exact inf_below (price_nonnegative all_anchor.2) core_receiver
  apply below_inf
  intro f hf
  rw [core_formula hf]
  exact core_minimal (core_admissible hf)

def dPrice := {z | ∃ f, Admissible coreLaw anchorSignal f ∧ z = corePrice f}

theorem anchored_minimum : IsLeast dPrice centralOpt := by
  rw [central_attained]
  refine ⟨⟨coreFit,core_admissible core_receiver,rfl⟩,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact core_minimal hf

theorem anchor_equality (ha : Admissible coreLaw anchorSignal f) :
    corePrice f = centralOpt ↔ f =ᵐ[volume] coreFit := by
  haveI := core_prob
  have hn : classical.source.real coreD ≠ 0 := (ENNReal.toReal_pos core_pos (measure_ne_top _ _)).ne'
  rw [central_attained,core_j ha,core_j (core_admissible core_receiver),mul_right_inj' hn]
  exact refit_eq core_moment ha _

end Wits.Gaussian.Reference.Rule
