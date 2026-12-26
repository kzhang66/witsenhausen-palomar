/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracRuleFit

@[expose] public section

/-! ### PracRuleCloudPrice -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}
variable {w v : ι → ℝ}

def vector (m u : ι → ℝ) (y : ℝ) (i : ι) := m i * gaussianPDFReal (u i) 1 y
def posterior (m u : ι → ℝ) (y : ℝ) := fitValue (vector m u y) u
def pointPrice (m u : ι → ℝ) (y : ℝ) := fitCost (vector m u y) u
def pointDensity (m u : ι → ℝ) (y : ℝ) := mom (vector m u y) u 0
def fittedNoise (m u : ι → ℝ) := ∫ y, pointPrice m u y

theorem vector_positive (h : Cloud m u) (y : ℝ) (i : ι) :
    0 ≤ vector m u y i := mul_nonneg (h.mass i) (gaussianPDFReal_nonneg ..)

theorem vector_meas (m u : ι → ℝ) (k : ℕ) :
    Measurable (fun y => mom (vector m u y) u k) := by
  unfold mom vector
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_const.mul (measurable_gaussianPDFReal ..)).mul measurable_const

theorem posterior_receiver (h : Cloud m u) : Receiver (posterior m u) :=
  ⟨(vector_meas m u 1).div (vector_meas m u 0),
    fun y => fit_range (vector_positive h y) h.signal⟩

theorem density_total (m u : ι → ℝ) :
    (∫ y, pointDensity m u y) = ∑ i, m i := by
  simp_rw [pointDensity,zeroth,vector]
  rw [integral_finsetSum _ (fun i _ => (integrable_gaussianPDFReal (u i) 1).const_mul (m i))]
  simp only [integral_const_mul,integral_gaussianPDFReal_eq_one _ one_ne_zero,mul_one]

theorem cloud_risk_int (hf : Receiver f) (u : ℝ) :
    Integrable (fun y => (u-f y)^2 * gaussianPDFReal u 1 y) := by
  apply translated_int u hf.1
  apply (integrable_const ((|u|+65)^2)).mono'
    (((measurable_const.sub (hf.1.comp (measurable_const.add measurable_id))).pow_const
      2).aestronglyMeasurable)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add le_rfl (hf.2 _))) 2

theorem cloud_risk (m u : ι → ℝ) (hf : Receiver f) :
    Integrable (fun y => sumLoss (vector m u y) u (f y)) ∧
    (∫ y, sumLoss (vector m u y) u (f y)) = ∑ i, m i * R f (u i) := by
  have he (y) : sumLoss (vector m u y) u (f y) =
      ∑ i, m i*((u i-f y)^2*gaussianPDFReal (u i) 1 y) :=
    Finset.sum_congr rfl fun i _ => by unfold vector;ring
  have hi (i : ι) (_ : i ∈ Finset.univ) := (cloud_risk_int hf (u i)).const_mul (m i)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  simp_rw [integral_const_mul,translated _ hf.1]

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleFitMono -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}
variable {w v : ι → ℝ}

theorem positive_loss (hw : ∀ i, 0 ≤ w i) (u : ι → ℝ) (a : ℝ) :
    0 ≤ sumLoss w u a := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem fit_nonneg (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, |u i| ≤ 65) :
    0 ≤ fitCost w u := by rw [← best_fit hw hu];exact positive_loss hw _ _

theorem weight_order (hv : ∀ i, v i ≤ w i) (u : ι → ℝ) (a : ℝ) :
    sumLoss v u a ≤ sumLoss w u a :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hv i) (sq_nonneg _)

theorem fit_gap (hv : ∀ i, 0 ≤ v i) (hle : ∀ i, v i ≤ w i) (hu : ∀ i, |u i| ≤ 65) :
    0 ≤ fitCost w u - fitCost v u ∧
    fitCost w u - fitCost v u ≤ 132^2*((∑ i, w i)-(∑ i, v i)) := by
  have hw (i) := (hv i).trans (hle i)
  constructor
  · rw [sub_nonneg,← best_fit hw hu]
    exact (compared_fit hv hu _).trans (weight_order hle _ _)
  rw [← best_fit hv hu]
  apply (sub_le_sub (compared_fit hw hu (fitValue v u)) le_rfl).trans
  rw [sumLoss,sumLoss,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have ha : |u i-fitValue v u| ≤ 132 :=
    (abs_sub _ _).trans ((add_le_add (hu i) (fit_range hv hu)).trans (by norm_num))
  have he := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at he
  rw [← sub_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (hle i))

end Wits.Gaussian.Reference.Rule
end
end
