/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADEvaluation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def nominalPrice (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  rowPrice 0.04 (fitted0 θ) (argX θ i x) (cellSeries θ i x)
def payable (θ : ℝ) (i : Fin 13) (x : ℝ) := argW θ i x*nominalPrice θ i x
def priceRate (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  2*0.04*(cellSeries θ i x-argX θ i x)*(argD θ i x-argV θ i x)+obsRate false false θ i x
def paidRate (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  rateW θ i x*nominalPrice θ i x + argW θ i x*priceRate θ i x

theorem nominal_price_eq (θ : ℝ) (i : Fin 13) (x : ℝ) :
    nominalPrice θ i x = 0.04*(cellSeries θ i x-argX θ i x)^2 + obsInt false false θ i x := rfl

theorem nominal_slope_eq (θ : ℝ) (i : Fin 13) (x : ℝ) :
    rowG (fitted0 θ) θ i x = 0.04*(cellSeries θ i x-argX θ i x) + obsInt false true θ i x := rfl

theorem phaseCost_formula (ht : |θ-pinned| ≤ 0.004) :
    phaseCost θ = ∑ i, referenceW (payable θ i) := by
  rw [phaseCost,actualL,fitted,phase_payment ht,phase_estimation ht,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : Continuous (argW θ i) := argW_cont continuous_const continuous_id i
  have hx : Continuous (argX θ i) := argX_cont continuous_const continuous_id i
  have hc : Continuous (payCell θ i) := hw.fun_mul (continuous_const.fun_mul
    (((series_cont θ i).sub hx).pow 2))
  have hh := hw.continuousOn.fun_mul (obs_continuousOn ht false false i).1
  rw [←uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hh
  simp only [referenceW,payable,nominal_price_eq,mul_add,←show ∀ x,
    payCell θ i x = argW θ i x*(0.04*(cellSeries θ i x-argX θ i x)^2) from fun _ => rfl,
    intervalIntegral.integral_add (hc.intervalIntegrable _ _) hh.intervalIntegrable]

theorem priceRate_diff (ht : |θ-pinned| < 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    HasDerivAt (fun t => nominalPrice t i x) (priceRate θ i x) θ := by
  have he := ((((argU_diff θ i x).sub (argX_diff θ i x)).pow 2).const_mul (0.04:ℝ)).add
    (obs_integral_diff ht hx false false i)
  convert he using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  unfold priceRate
  ring

theorem paidRate_diff (ht : |θ-pinned| < 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    HasDerivAt (fun t => payable t i x) (paidRate θ i x) θ :=
  (argW_diff θ i x).mul (priceRate_diff ht hx i)

end Wits.Gaussian.V13.FixedPath
