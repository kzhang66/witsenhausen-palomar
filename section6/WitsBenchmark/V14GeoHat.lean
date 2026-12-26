/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoLogRatio
public import WitsBenchmark.V14GeoArithmetic_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

def hatPoly (a x : ℝ) := (1-x/0.1)*(1-a*x/25-x^2/50)
def hatMass (p : Parameters) (r d : ℝ) :=
  ∫ x in (0:ℝ)..0.1, (1-x/0.1)*dens p (r+d*x)
def fullWeight : ℝ := 0.1*(1-0.1^2/300)

theorem half_hat_integral (a : ℝ) :
    (∫ x in (0:ℝ)..0.1, hatPoly a x) = 0.1/2*(1-a*0.1/75-0.1^2/300) := by
  let G (x : ℝ) := x-x^2/(2*0.1)-(x^2/2-x^3/(3*0.1))*(a/25)-
    (x^3/3-x^4/(4*0.1))/50
  have he (x : ℝ) : HasDerivAt G (hatPoly a x) x := by
    have h := hasDerivAt_id' x
    unfold G
    convert (((h.sub ((h.pow 2).div_const (2*0.1))).sub
      ((((h.pow 2).div_const 2).sub ((h.pow 3).div_const (3*0.1))).mul_const (a/25))).sub
      ((((h.pow 3).div_const 3).sub ((h.pow 4).div_const (4*0.1))).div_const 50)) using 1
    unfold hatPoly
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => he x)
    ((show Continuous (hatPoly a) by unfold hatPoly;fun_prop).intervalIntegrable _ _)]
  unfold G
  ring

theorem half_hat (hp : p.σ=5) (r : ℝ) (hd : d^2 = 1) :
    0.1/2*(1-r*d*0.1/75-0.1^2/300)*dens p r ≤ hatMass p r d := by
  rw [← half_hat_integral,← intervalIntegral.integral_mul_const,hatMass]
  have hc : Continuous (dens p) := continuous_iff_continuousAt.mpr
    (fun t => (dens_diff hp t).continuousAt)
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((show Continuous (fun x => hatPoly (r*d) x * dens p r) by unfold hatPoly;fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x => (1-x/0.1)*dens p (r+d*x)) by fun_prop).intervalIntegrable _ _)
  intro x hx
  rw [hatPoly,mul_assoc,shift_density hp,mul_pow,hd,one_mul]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ((div_le_one (by norm_num : (0:ℝ) < 0.1)).mpr hx.2))
  rw [mul_comm (dens p r)]
  apply mul_le_mul_of_nonneg_right _ (show 0 ≤ dens p r from gaussianPDFReal_nonneg ..)
  linarith only [Real.add_one_le_exp (-r*(d*x)/25-x^2/50)]

theorem full_hat (hp : p.σ=5) (r : ℝ) :
    fullWeight*dens p r ≤ hatMass p r (-1)+hatMass p r 1 := by
  unfold fullWeight
  linarith only [half_hat hp r (by norm_num : (-1:ℝ)^2 = 1),half_hat hp r (by norm_num : (1:ℝ)^2=1)]

theorem left_knot (hp : p.σ=5) (hr : r ≤ 11.4+4.2) :
    fullWeight*(0.977/2)*dens p r ≤ hatMass p r 1 := by
  have hh := mul_le_mul_of_nonneg_right (source_hats hr).2.le
    (show 0 ≤ dens p r from gaussianPDFReal_nonneg ..)
  unfold fullWeight
  linarith only [hh,half_hat hp r (by norm_num : (1:ℝ)^2=1),
    show 0 ≤ dens p r from gaussianPDFReal_nonneg ..]

theorem right_knot (hp : p.σ=5) (hr : 0 ≤ r) :
    fullWeight/2*dens p r ≤ hatMass p r (-1) := by
  unfold fullWeight
  linarith only [half_hat hp r (by norm_num : (-1:ℝ)^2=1),
    mul_nonneg hr (show 0 ≤ dens p r from gaussianPDFReal_nonneg ..)]

theorem hat_endpoint (hp : p.σ=5) (hr : r ∈ Icc a b) (s : ℝ) :
    fullWeight*min (dens p (a+s)/tail p a) (dens p (b+s)/tail p b) ≤
      (hatMass p (r+s) (-1)+hatMass p (r+s) 1)/tail p r := by
  apply le_trans (mul_le_mul_of_nonneg_left (density_endpoint hp s hr)
    (by norm_num [fullWeight] : 0 ≤ fullWeight))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (full_hat hp (r+s)) (tpos p _).le

end Wits.Gaussian.V14.Geo
