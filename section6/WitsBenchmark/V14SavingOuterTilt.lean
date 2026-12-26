/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterFinish

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {c L : ℝ}

theorem tilt_order (hp : p.σ=5) (ha : a ≤ 20) (hc : 0 ≤ c) (hx : x ≤ a) :
    (a-x-c)*dens p x ≤ (a-x-c)*exp (0.8*(a-x))*(dens p (a-c)/exp (0.8*c)) := by
  have ht : dens p x = dens p (a-c)*exp (((a-c)^2-x^2)/50) := by
    rw [dens_exp hp,dens_exp hp,mul_assoc,←exp_add]
    ring_nf
  rw [ht,show (a-x-c)*exp (0.8*(a-x))*(dens p (a-c)/exp (0.8*c)) =
      (a-x-c)*(dens p (a-c)*exp (0.8*(a-x)-0.8*c)) by rw [exp_sub];ring]
  rcases le_total 0 (a-x-c) with h|h
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
      (Calc.density_pos p _).le) h
    linarith only [mul_nonneg h (by linarith only [hc,ha,hx] : 0 ≤ 40-a+c-x)]
  refine mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
      (Calc.density_pos p _).le) h
  linarith only [mul_nonpos_of_nonpos_of_nonneg h
    (by linarith only [hc,ha,hx] : 0 ≤ 40-a+c-x)]

def tiltPrimitive (a c x : ℝ) :=
  1.25*(c+1.25-a+x)*exp (0.8*(a-x))

theorem tilt_deriv (a c x : ℝ) : HasDerivAt (tiltPrimitive a c)
    ((a-x-c)*exp (0.8*(a-x))) x := by
  refine HasDerivAt.congr_deriv (((((hasDerivAt_id' x).const_add (c+1.25-a)).const_mul 1.25).mul
    (((hasDerivAt_id' x).const_sub a).const_mul 0.8).exp)) (Eq.symm ?_)
  ring

theorem tilt_integral (a c : ℝ) (hl : 0 ≤ L) :
    (∫ x in Ioc (a-L) a, (a-x-c)*exp (0.8*(a-x))) =
    1.25*((c+1.25)-(c+1.25-L)*exp (0.8*L)) := by
  rw [←intervalIntegral.integral_of_le (sub_le_self a hl),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=tiltPrimitive a c)
      (fun x _ => tilt_deriv a c x) ((by fun_prop : Continuous
      (fun x => (a-x-c)*exp (0.8*(a-x)))).intervalIntegrable _ _)]
  unfold tiltPrimitive
  rw [sub_self,mul_zero,exp_zero,sub_sub_cancel]
  ring

theorem tilt_mean (hp : p.σ=5) (ha : a ≤ 20) (hc : 0 ≤ c) (hl : 0 ≤ L)
    (he : c+1.25 ≤ (c+1.25-L)*exp (0.8*L)) :
    (∫ x in Ioc (a-L) a, (a-x-c)*dens p x) ≤ 0 := by
  let M := dens p (a-c)/exp (0.8*c)
  have hm : 0 < M := div_pos (Calc.density_pos p _) (exp_pos _)
  have h₁ : Continuous (fun x => (a-x-c)*dens p x) := by
    unfold dens gaussianPDFReal;fun_prop
  have h₂ : Continuous (fun x => (a-x-c)*exp (0.8*(a-x))*M) := by fun_prop
  apply (setIntegral_mono_on (h₁.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (h₂.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
    (fun x hx => tilt_order hp ha hc hx.2)).trans
  rw [integral_mul_const,tilt_integral a c hl]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr he)) hm.le


end Wits.Gaussian.V14.Geo.OuterTrial
