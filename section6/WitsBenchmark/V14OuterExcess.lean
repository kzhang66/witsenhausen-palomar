/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterDens
public import WitsBenchmark.V14OuterMassLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

open Parameters Central
variable {p : Parameters} {r v : ℝ}

theorem continuous_dens (hp : p.σ = 5) : Continuous (dens p) :=
  continuous_iff_continuousAt.mpr (fun x => (source_d hp x).continuousAt)

theorem integrate_density (p : Parameters) (f : ℝ → ℝ) (hr : r ≤ v) :
    (∫ x in Ioc r v, f x ∂p.source) = ∫ x in r..v, f x * dens p x := by
  rw [←integral_indicator measurableSet_Ioc,source,integral_gaussianReal_eq_integral_smul p.Vpos,
    intervalIntegral.integral_of_le hr,←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul,indicator]
  split <;> simp [dens,mul_comm]

theorem weighted_excess (hp : p.σ = 5) (hr : r ≤ v) :
    (∫ x in Ioc r v, r * (x-r)-25 ∂p.source) ≤ 0 := by
  have hc := continuous_dens hp
  have hd (x : ℝ) : HasDerivAt (fun y => (-25*(y-r))*dens p y)
      (((x-r)*x-25)*dens p x) x := by
    convert (((hasDerivAt_id' x).sub_const r).const_mul (-25)).mul (source_d hp x) using 1
    ring
  rw [integrate_density p _ hr]
  have hi : IntervalIntegrable (fun x => ((x-r)*x-25)*dens p x) volume r v :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine le_trans (b:=∫ x in r..v, ((x-r)*x-25)*dens p x)
    (intervalIntegral.integral_mono_on hr (Continuous.intervalIntegrable (by fun_prop) _ _) hi ?_) ?_
  · intro x hx
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (x-r)])
      (show 0 ≤ dens p x from gaussianPDFReal_nonneg ..)
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
    rw [sub_self,mul_zero,zero_mul,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_nonneg.mpr hr))
      (gaussianPDFReal_nonneg ..)

theorem interval_mass_pos (p : Parameters) (hr : r < v) : 0 < p.source.real (Ioc r v) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro hz
  have hn := gaussianReal_absolutelyContinuous' 0 p.Vpos hz
  rw [Real.volume_Ioc,ENNReal.ofReal_eq_zero] at hn
  exact not_lt_of_ge hn (sub_pos.mpr hr)

theorem excess_integrable (p : Parameters) (r v : ℝ) :
    Integrable (fun x => x-r) (p.source.restrict (Ioc r v)) :=
  ((show Continuous (fun x : ℝ => x-r) by fun_prop).integrableOn_Icc
    (μ:=p.source)).mono_set Ioc_subset_Icc_self

theorem gaussian_excess (hp : p.σ = 5) (hr : 0 < r) (hv : r ≤ v) :
    (∫ x in Ioc r v, x-r ∂p.source) ≤ p.source.real (Ioc r v) * (25/r) := by
  have he := weighted_excess hp hv
  rw [integral_sub ((excess_integrable p r v).const_mul r) (integrable_const _),
    integral_const_mul,setIntegral_const,smul_eq_mul] at he
  rw [←mul_div_assoc,le_div_iff₀ hr]
  linarith only [he]

end Wits.Gaussian.V14.Outer
