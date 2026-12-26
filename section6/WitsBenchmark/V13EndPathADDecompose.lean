/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADFlux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem offset_value (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (hx : |x| ≤ 1) :
    (∫ y, postOffset θ i x y) = argW θ i x *
      (obsRate false false θ i x-2*argD θ i x*obsInt false true θ i x) := by
  have hd : Integrable (activeDot false θ i x) := (obs_integrability ht hx false false i).2
  have hg : Integrable (activeObs true θ i x) := (obs_integrability ht hx false true i).1
  rw [show postOffset θ i x = (fun y => argW θ i x*
      (activeDot false θ i x y-2*argD θ i x*activeObs true θ i x y)) by rfl,
    integral_const_mul,integral_sub hd (hg.const_mul _),integral_const_mul]
  rfl

theorem point_rate_split (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (hx : |x| ≤ 1) :
    paidRate θ i x = sourceTest false (fitted0 θ) θ i x +
      fluxSlope θ i x + ∫ y, postOffset θ i x y := by
  have hl := wide_len ht i
  rw [offset_value ht i hx,paidRate,priceRate,fluxSlope,spaceRate]
  change _ = argW θ i x*(2*rowG (fitted0 θ) θ i x*argE θ i x) + _ + _
  rw [ell_formula,nominal_slope_eq,argW_eq]
  field_simp
  ring

theorem source_rate_cont (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    ContinuousOn (sourceTest false (fitted0 θ) θ i) (Icc (-1:ℝ) 1) := by
  have hw : Continuous (argW θ i) := argW_cont continuous_const continuous_id i
  exact hw.continuousOn.mul ((continuousOn_const.mul (price_regular ht i).2.1).mul
    (argE_cont θ i).continuousOn)

theorem offset_integrable (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    IntervalIntegrable (fun x => ∫ y, postOffset θ i x y) volume (-1:ℝ) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact (phase_product (offset_cont ht i) (commonCap_int.const_mul 2)
    (fun x hx => offset_bound ht hx i)).integral_prod_left

end Wits.Gaussian.V13.FixedPath
