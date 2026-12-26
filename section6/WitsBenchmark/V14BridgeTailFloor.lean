/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.I94
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.TailPair
open Reference
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem density_floor {x : ℝ} (hl : 0 ≤ x) (hr : x ≤ 71.75) :
    1e-46 ≤ gaussianPDFReal 0 (⟨classical.σ^2,sq_nonneg _⟩ : ℝ≥0) x := by
  have hu : Real.exp 1 ≤ 2.719 := by linarith only [Real.exp_one_lt_d9]
  have hp : Real.sqrt (2*Real.pi*25) ≤ 15 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, by linarith only [Real.pi_lt_four]⟩
  have hn : Real.exp (x^2/50) ≤ 2.719^103 := by
    apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le hu 103)
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    norm_num
    nlinarith only [sq_le_sq' (by linarith : -71.75 ≤ x) hr]
  have he : Real.sqrt (2*Real.pi*25) * Real.exp (x^2/50) ≤ 15*(2.719^103) :=
    mul_le_mul hp hn (Real.exp_pos _).le (by norm_num)
  change _ ≤ (Real.sqrt (2*Real.pi*(5:ℝ)^2))⁻¹ * Real.exp (-(x-0)^2/(2*5^2))
  rw [sub_zero,neg_div,Real.exp_neg,←mul_inv]
  norm_num only [show (5:ℝ)^2=25 by norm_num,show (2:ℝ)*25=50 by norm_num]
  rw [← one_div,le_div_iff₀ (by positivity)]
  linarith only [he]

set_option backward.isDefEq.respectTransparency false in
theorem price_floor {g : ℝ → ℝ} (hi : Integrable g classical.source)
    (hn : ∀ x, 0 ≤ g x) {a : ℝ} (ha : 0 ≤ a) (hb : a+0.24 ≤ 71.75)
    (h : ∀ x ∈ Icc a (a+0.24), 1.8e-8 ≤ g x) :
    4.32e-55 ≤ ∫ x, g x ∂classical.source := by
  let A := Icc a (a+0.24)
  have hm : MeasurableSet A := measurableSet_Icc
  have hf : Integrable (A.indicator (fun _ => (1.8e-54:ℝ))) volume := by
    rw [integrable_indicator_iff hm]
    exact integrableOn_const (ne_of_lt ((by unfold A;rw [Real.volume_Icc];finiteness)))
  have hu : (∫ x, A.indicator (fun _ => (1.8e-54:ℝ)) x) = 4.32e-55 := by
    rw [integral_indicator hm,setIntegral_const,Measure.real,Real.volume_Icc,
        add_sub_cancel_left,ENNReal.toReal_ofReal (by norm_num)]
    norm_num [smul_eq_mul]
  have hd := ((integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (.of_forall fun x => ENNReal.ofReal_lt_top)).mp
       (show Integrable g (volume.withDensity (gaussianPDF 0 (⟨classical.σ^2,sq_nonneg _⟩ : ℝ≥0))) by
        rwa [←gaussianReal_of_var_ne_zero _ classical.Vpos]))
  simp only [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul] at hd
  rw [←hu,Parameters.source,integral_gaussianReal_eq_integral_smul classical.Vpos]
  simp only [smul_eq_mul]
  apply integral_mono hf hd
  intro x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    exact le_trans (by norm_num : (1.8e-54:ℝ) ≤ 1e-46 * 1.8e-8)
      (mul_le_mul (density_floor (ha.trans hx.1) (hx.2.trans hb)) (h x hx)
        (by norm_num) (gaussianPDFReal_nonneg ..))
  rw [indicator_of_notMem hx]
  exact mul_nonneg (gaussianPDFReal_nonneg ..) (hn x)

end Wits.Gaussian.V14.TailPair
