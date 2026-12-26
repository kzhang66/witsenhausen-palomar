/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterLimits
public import WitsBenchmark.V14OuterComparison

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit.Fill
open Central Parameters
variable {p : Parameters} {x v a e u w : ℝ}

theorem displacement (hv : 0.017*dens p x*v^2 ≤ Switches.energy u w a) {d b : ℝ}
    (he : Switches.energy u w a < e)
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hx : d ≤ dens p x)
    (h : e ≤ 0.017*d*b^2) :
    |v| < b := by
  by_contra! hn
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ)≤0.017))
    (pow_le_pow_left₀ hb hn 2) (sq_nonneg _) (mul_nonneg (by norm_num) (hd.trans hx))
  rw [sq_abs] at hh
  exact (he.trans_le (h.trans (hh.trans hv))).false

theorem dens2432 (hp : p.σ = 5) (hx : |x| ≤ 24.32) : 5.80e-7 ≤ dens p x := by
  have h := exp_floor (-5914624) 51957874210747 (by decide +kernel)
  push_cast at h
  have he := pow_le_pow_left₀ (by norm_num) h 4
  rw [←Real.exp_nat_mul] at he
  push_cast at he
  have hh := he.trans (Real.exp_le_exp.mpr
    (show (4:ℝ)*(-5914624/2000000) ≤ -(x^2)/50 by
      linarith only [pow_le_pow_left₀ (abs_nonneg _) hx 2,sq_abs x]))
  rw [dens_eq hp]
  exact le_trans (by norm_num : (5.80e-7:ℝ) ≤ 0.39894/5*(51957874210747/1000000000000000)^4)
    (mul_le_mul (div_le_div_of_nonneg_right Gap.Lift.normal_low.le (by norm_num))
      hh (by norm_num) (by positivity))

theorem move2432 (hp : p.σ = 5) (hx : |x| ≤ 24.32)
    (hv : 0.017*dens p x*v^2 ≤ Switches.energy u w a) (he : Switches.energy u w a < 2.125e-11) :
    |v| < 0.070 :=
  displacement hv he (by norm_num) (by norm_num) (dens2432 hp hx) (by norm_num)

theorem dens171 (hp : p.σ = 5) (hx : |x| ≤ 17.1) : 2.30e-4 ≤ dens p x := by
  have h := exp_floor (-2924100) 231758360412968 (by decide +kernel)
  push_cast at h
  have he := pow_le_pow_left₀ (by norm_num) h 4
  rw [←Real.exp_nat_mul] at he
  push_cast at he
  have hh := he.trans (Real.exp_le_exp.mpr
    (show (4:ℝ)*(-2924100/2000000) ≤ -(x^2)/50 by
      linarith only [pow_le_pow_left₀ (abs_nonneg _) hx 2,sq_abs x]))
  rw [dens_eq hp]
  exact le_trans (by norm_num : (2.30e-4:ℝ) ≤ 0.39894/5*(231758360412968/1000000000000000)^4)
    (mul_le_mul (div_le_div_of_nonneg_right Gap.Lift.normal_low.le (by norm_num))
      hh (by norm_num) (by positivity))

theorem move171 (hp : p.σ = 5) (hx : |x| ≤ 17.1)
    (hv : 0.017*dens p x*v^2 ≤ Switches.energy u w a) (he : Switches.energy u w a < 2.125e-11) :
    |v| < 0.004 :=
  displacement hv he (by norm_num) (by norm_num) (dens171 hp hx) (by norm_num)

theorem dens2425 (hp : p.σ = 5) (hx : |x| ≤ 24.25) : 6.22e-7 ≤ dens p x := by
  have h := exp_floor (-5880625) 52848682287077 (by decide +kernel)
  push_cast at h
  have he := pow_le_pow_left₀ (by norm_num) h 4
  rw [←Real.exp_nat_mul] at he
  push_cast at he
  have hh := he.trans (Real.exp_le_exp.mpr
    (show (4:ℝ)*(-5880625/2000000) ≤ -(x^2)/50 by
      linarith only [pow_le_pow_left₀ (abs_nonneg _) hx 2,sq_abs x]))
  rw [dens_eq hp]
  exact le_trans (by norm_num : (6.22e-7:ℝ) ≤ 0.39894/5*(52848682287077/1000000000000000)^4)
    (mul_le_mul (div_le_div_of_nonneg_right Gap.Lift.normal_low.le (by norm_num))
      hh (by norm_num) (by positivity))

theorem move2425 (hp : p.σ = 5) (hx : |x| ≤ 24.25)
    (hv : 0.017*dens p x*v^2 ≤ Switches.energy u w a) (he : Switches.energy u w a < 5.928e-15) :
    |v| < 0.00075 :=
  displacement hv he (by norm_num) (by norm_num) (dens2425 hp hx) (by norm_num)

theorem dens32 (hp : p.σ = 5) (hx : |x| ≤ 32) : 1.01e-10 ≤ dens p x := by
  have h := exp_floor (-10240000) 5975963134776 (by decide +kernel)
  push_cast at h
  have he := pow_le_pow_left₀ (by norm_num) h 4
  rw [←Real.exp_nat_mul] at he
  push_cast at he
  have hh := he.trans (Real.exp_le_exp.mpr
    (show (4:ℝ)*(-10240000/2000000) ≤ -(x^2)/50 by
      linarith only [pow_le_pow_left₀ (abs_nonneg _) hx 2,sq_abs x]))
  rw [dens_eq hp]
  exact le_trans (by norm_num : (1.01e-10:ℝ) ≤ 0.39894/5*(5975963134776/1000000000000000)^4)
    (mul_le_mul (div_le_div_of_nonneg_right Gap.Lift.normal_low.le (by norm_num))
      hh (by norm_num) (by positivity))

theorem move32 (hp : p.σ = 5) (hx : |x| ≤ 32)
    (hv : 0.017*dens p x*v^2 ≤ Switches.energy u w a) (he : Switches.energy u w a < 5.928e-15) :
    |v| < 0.0615 :=
  displacement hv he (by norm_num) (by norm_num) (dens32 hp hx) (by norm_num)
end Debit.Fill

end Wits.Gaussian.V14.Outer
