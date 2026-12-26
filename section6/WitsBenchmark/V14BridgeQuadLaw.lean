/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeQuadSum
public import WitsBenchmark.V14InlineTransferZEnvSixth_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
open Real Central InlineTransfer.Envelope
variable {s : Bool} {x y : ℝ} {j : Col}

theorem density_change (x y : ℝ) (s : Bool) (j : Col) :
    (∫ t in Ioc x y, target s j t - coord (cap s j) ∂classical.source) =
      (unitFactor/5/exp (offset s)) * (∫ t in Ioc x y, excess s j t) := by
  rw [←integral_const_mul,←integral_indicator measurableSet_Ioc,source,
    integral_gaussianReal_eq_integral_smul classical.Vpos,←integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [smul_eq_mul,indicator]
  split
  · change dens classical t * _ = _
    rw [Local.Numbers.source_density (p:=classical) rfl t,excess,weight,exp_sub]
    field_simp
  simp

theorem group_price (hxy : x < y) (h : (∫ t in Ioc x y, excess s j t) ≤ 0) :
    (∫ t, target s j t ∂group (Ioc x y)) ≤ coord (cap s j) := by
  have hm : classical.source (Ioc x y) ≠ 0 := by
    intro hz
    have hx := gaussianReal_absolutelyContinuous' 0 classical.Vpos hz
    rw [Real.volume_Ioc,ENNReal.ofReal_eq_zero] at hx
    exact (not_le_of_gt hxy) (sub_nonpos.mp hx)
  have hp := ENNReal.toReal_pos hm (measure_ne_top _ _)
  have hv : (∫ t in Ioc x y, target s j t - coord (cap s j) ∂classical.source) ≤ 0 := by
    rw [density_change]
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (div_nonneg Gaussian.norm_pos.le (by norm_num)) (exp_pos _).le) h
  rw [integral_sub (target_cont s j).integrableOn_Ioc continuous_const.integrableOn_Ioc,
    setIntegral_const,smul_eq_mul,Measure.real,sub_nonpos] at hv
  rw [group,ProbabilityTheory.cond,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    inv_mul_le_iff₀ hp]
  exact hv

end Wits.Gaussian.V14.CheckedQuad
