/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.Channel
public import WitsBenchmark.V13EndFlowCells

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

open V13.Flow
variable {μ : Measure ℝ} {S h : ℝ → ℝ}

theorem conditional_expectation (hs : Measurable S) (y : ℝ) :
    post (μ.map S) y = (∫ x, S x * gauss (y-S x) ∂μ)/(∫ x, gauss (y-S x) ∂μ) := by
  have hs' : (∫ x, S x * gauss (y-S x) ∂μ) = unitFactor*M (μ.map S) y := by
    have hc : Continuous (fun u => u*W y u) := continuous_id.mul (Wcont y)
    rw [M,integral_map hs.aemeasurable hc.aestronglyMeasurable,←integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by dsimp only;rw [gauss_eq,normalize];ring)
  have hz : (∫ x, gauss (y-S x) ∂μ) = unitFactor*Z (μ.map S) y := by
    rw [Z,integral_map hs.aemeasurable (Wcont y).aestronglyMeasurable,←integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by dsimp only;rw [gauss_eq,normalize])
  rw [hs',hz,mul_div_mul_left _ _ norm_pos.ne']
  rfl

variable [IsFiniteMeasure μ]

theorem finite_estimation (hs : Measurable S) (hm : Measurable h) {B : ℝ}
    (h₀ : ∀ᵐ x ∂μ, |S x| ≤ B) (h₁ : ∀ y, |h y| ≤ B) :
    Integrable (squareErr S h) (μ.prod noise) := by
  apply (integrable_const ((B+B)^2)).mono'
  · exact (show Measurable (squareErr S h) by unfold squareErr;fun_prop).aestronglyMeasurable
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae h₀] with p hp
    unfold squareErr
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hp (h₁ _))) 2

theorem finite_weighted_int (hs : Measurable S) (hm : Measurable h) (hest : Integrable (squareErr S h) (μ.prod noise)) :
    Integrable (Function.uncurry (weighted S h)) (μ.prod volume) := by
  have hf : Measurable (Function.uncurry (weighted S h)) := by
    unfold Function.uncurry weighted gaussianPDFReal
    fun_prop
  apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hest.prod_right_ae] with x hx
    exact translated_int (S x) hm hx
  · apply hest.integral_prod_left.congr
    refine .of_forall fun x => ?_
    change R h (S x) = ∫ y, ‖weighted S h x y‖
    rw [translated _ hm]
    exact integral_congr_ae (.of_forall fun y => by
      dsimp only
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ weighted S h x y from
        mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg _ _ _))]; rfl)

theorem finite_law_risk (hs : Measurable S) (hm : Measurable h) (hest : Integrable (squareErr S h) (μ.prod noise)) :
    Integrable (densityLoss (μ.map S) h) ∧
    (∫ p, squareErr S h p ∂μ.prod noise) = risk (μ.map S) h := by
  have hi := finite_weighted_int hs hm hest
  have he := funext (law_density (μ := μ) hs h)
  refine ⟨he.symm ▸ hi.integral_prod_right,?_⟩
  unfold risk
  rw [he,← integral_integral_swap hi,integral_prod _ hest]
  exact integral_congr_ae (.of_forall fun x => translated (S x) hm)

end Wits.Gaussian.V14.Outer
