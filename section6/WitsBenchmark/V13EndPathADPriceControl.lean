/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADPrice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem price_regular (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    ContinuousOn (nominalPrice θ i) (Icc (-1:ℝ) 1) ∧
    ContinuousOn (rowG (fitted0 θ) θ i) (Icc (-1:ℝ) 1) ∧
    ContinuousOn (priceRate θ i) (Icc (-1:ℝ) 1) := by
  have hx : Continuous (argX θ i) := argX_cont continuous_const continuous_id i
  have hv : Continuous (argV θ i) := argV_cont continuous_const continuous_id i
  have hd : Continuous (argD θ i) := argD_cont continuous_const continuous_id i
  have h := (series_cont θ i).sub hx
  have hh := obs_continuousOn ht false false i
  rw [funext (nominal_price_eq θ i),funext (nominal_slope_eq θ i)]
  exact ⟨(continuous_const.mul (h.pow 2)).continuousOn.add hh.1,
    (continuous_const.mul h).continuousOn.add (obs_continuousOn ht false true i).1,
    ((continuous_const.mul h).mul (hd.sub hv)).continuousOn.add hh.2⟩

theorem pay_regular (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    ContinuousOn (payable θ i) (Icc (-1:ℝ) 1) ∧
    ContinuousOn (paidRate θ i) (Icc (-1:ℝ) 1) := by
  have hw : Continuous (argW θ i) := argW_cont continuous_const continuous_id i
  have hd : Continuous (rateW θ i) := rateW_cont continuous_const continuous_id i
  have hh := price_regular ht i
  exact ⟨hw.continuousOn.mul hh.1,(hd.continuousOn.mul hh.1).add (hw.continuousOn.mul hh.2.2)⟩

theorem pay_uniform (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    |paidRate θ i x| ≤ 20000+(∫ y, commonCap y) := by
  obtain ⟨hn,hv,_,hu,hd,_⟩ := phase_sizes ht hx i
  have hp : |nominalPrice θ i x| ≤ 9700 := real_row_range (wide_fit ht) hu hn false
  have hw := wide_mass ht i x
  have hr : |obsRate false false θ i x| ≤ ∫ y, commonCap y := by
    rw [←Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le commonCap_int (.of_forall fun y =>
      (Real.norm_eq_abs _).le.trans (active_common ht hx false i y).2)
  have hh : |priceRate θ i x| ≤ 100+∫ y, commonCap y := by
    rw [priceRate]
    refine (abs_add_le _ _).trans (add_le_add ?_ hr)
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2*0.04)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hu hn))
      (by norm_num)) ((abs_sub _ _).trans (add_le_add hd hv)) (abs_nonneg _)
      (by norm_num)).trans (by norm_num)
  rw [paidRate]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hw.1]
  have h₁ := mul_le_mul (rateW_relative ht hx i) hp (abs_nonneg _) (by linarith only [hw.1])
  linarith only [h₁,hh,hw.2,mul_le_of_le_one_left (abs_nonneg (priceRate θ i x))
    (hw.2.trans (by norm_num))]

end Wits.Gaussian.V13.FixedPath
