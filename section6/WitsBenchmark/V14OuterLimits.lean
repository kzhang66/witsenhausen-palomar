/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterExcessDebit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Central Parameters
variable {p : Parameters} {x : ℝ}

theorem exp_floor (k n : ℤ) (h : n ≤ Gap.Lift.e k) :
    (n:ℝ)/1000000000000000 ≤ Real.exp ((k:ℝ)/2000000) :=
  (div_le_div_of_nonneg_right ((Int.cast_le (R:=ℝ)).mpr h)
    (show (0:ℝ) ≤ 1000000000000000 by norm_num)).trans (Gap.Lift.down k)

theorem dens_eq (hp : p.σ = 5) (x : ℝ) :
    dens p x = (Real.sqrt (2*Real.pi))⁻¹/5 * Real.exp (-(x^2)/50) := by
  have hc : ∀ z, dens p z = (Real.sqrt (2*Real.pi*p.σ^2))⁻¹*Real.exp (-(z-0)^2/(2*p.σ^2)) := fun _ => rfl
  rw [hc,hp]
  simp only [sub_zero]
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num)]
  ring

theorem dens47 (hp : p.σ = 5) : dens p 47 ≤ 5.19e-21 := by
  have h := exp_floor 88360000 15385000000000000000000000000000000 (by decide +kernel)
  rw [show ((88360000:ℤ):ℝ)/2000000 = 47^2/50 by norm_num] at h
  push_cast at h
  rw [dens_eq hp,neg_div,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [Gap.Lift.normal_high,h]

theorem dens485 (hp : p.σ = 5) : dens p 48.5 ≤ 2.958e-22 := by
  have h := exp_floor 94090000 269990000000000000000000000000000000 (by decide +kernel)
  rw [show ((94090000:ℤ):ℝ)/2000000 = 48.5^2/50 by norm_num] at h
  push_cast at h
  rw [dens_eq hp,neg_div,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [Gap.Lift.normal_high,h]

theorem dens4036 (hp : p.σ = 5) : dens p 40.36 ≤ 5.68e-16 := by
  have h := exp_floor 65157184 140820000000000000000000000000 (by decide +kernel)
  rw [show ((65157184:ℤ):ℝ)/2000000 = 40.36^2/50 by norm_num] at h
  push_cast at h
  rw [dens_eq hp,neg_div,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [Gap.Lift.normal_high,h]

theorem cut_outer (hp : p.σ = 5) (hx : |x| ≤ 40.373) : 5.53e-16 ≤ dens p x := by
  have h := exp_floor (-16299792) 288760000000 (by decide +kernel)
  push_cast at h
  have he := pow_le_pow_left₀ (by norm_num) h 4
  rw [←Real.exp_nat_mul] at he
  push_cast at he
  have hh := he.trans (Real.exp_le_exp.mpr
    (show (4:ℝ)*(-16299792/2000000) ≤ -(x^2)/50 by
      linarith only [pow_le_pow_left₀ (abs_nonneg _) hx 2,sq_abs x]))
  rw [dens_eq hp]
  exact le_trans (by norm_num : (5.53e-16:ℝ) ≤ 0.39894/5*(288760000000/1000000000000000)^4)
    (mul_le_mul (div_le_div_of_nonneg_right Gap.Lift.normal_low.le (by norm_num))
      hh (by norm_num) (by positivity))

theorem cut_inner (hp : p.σ = 5) (hx : |x| ≤ 31.974) : 1.04e-10 ≤ dens p x := by
  have h := exp_floor (-10223367) 6025800000000 (by decide +kernel)
  push_cast at h
  have he := pow_le_pow_left₀ (by norm_num) h 4
  rw [←Real.exp_nat_mul] at he
  push_cast at he
  have hh := he.trans (Real.exp_le_exp.mpr
    (show (4:ℝ)*(-10223367/2000000) ≤ -(x^2)/50 by
      linarith only [pow_le_pow_left₀ (abs_nonneg _) hx 2,sq_abs x]))
  rw [dens_eq hp]
  exact le_trans (by norm_num : (1.04e-10:ℝ) ≤ 0.39894/5*(6025800000000/1000000000000000)^4)
    (mul_le_mul (div_le_div_of_nonneg_right Gap.Lift.normal_low.le (by norm_num))
      hh (by norm_num) (by positivity))
end Debit

end Wits.Gaussian.V14.Outer
