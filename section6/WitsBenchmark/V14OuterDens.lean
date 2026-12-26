/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterTail
public import Wits.Variation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

open Parameters Central
variable {p : Parameters}
theorem source_d (hp : p.σ = 5) (x : ℝ) :
    HasDerivAt (dens p) ((-x/25)*dens p x) x := by
  have hc : ∀ z, dens p z = (Real.sqrt (2*Real.pi*p.σ^2))⁻¹*Real.exp (-(z-0)^2/(2*p.σ^2)) := fun _ => rfl
  rw [show dens p = _ from funext hc,hp]
  simp only [sub_zero]
  refine HasDerivAt.congr_deriv ((((((hasDerivAt_id' x).fun_pow 2).fun_neg).div_const (2*5^2)).exp).const_mul _) ?_
  push_cast
  ring

theorem source_dd (hp : p.σ = 5) (x : ℝ) :
    HasDerivAt (deriv (dens p)) ((x^2/625-1/25)*dens p x) x := by
  rw [show deriv (dens p) = fun t => (-t/25)*dens p t from funext fun y => (source_d hp y).deriv]
  convert (((hasDerivAt_id' x).neg).div_const 25).mul (source_d hp x) using 1
  try any_goals (funext _; rfl)
  simp only [Pi.neg_apply]
  ring

theorem relative_dd (hp : p.σ = 5) {x : ℝ} (hx : |x| ≤ 50) :
    |deriv (deriv (dens p)) x| ≤ 4 * dens p x := by
  rw [(source_dd hp x).deriv,abs_mul,abs_of_nonneg (show 0 ≤ dens p x from gaussianPDFReal_nonneg ..)]
  apply mul_le_mul_of_nonneg_right _ (gaussianPDFReal_nonneg ..)
  rw [abs_le]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hh
  constructor <;> linarith only [hh,sq_nonneg x]

theorem local_ratio (hp : p.σ = 5) {x m : ℝ} (hm : |m| ≤ 50) (hx : |x-m| ≤ 0.0001) :
    dens p x ≤ 1.001*dens p m := by
  have hi : Real.exp (-(2*m*(x-m)+(x-m)^2)/50) ≤ 1.001 := by
    have hh := mul_le_mul hm hx (abs_nonneg _) (by norm_num)
    rw [←abs_mul] at hh
    have hk : -(2*m*(x-m)+(x-m)^2)/50 ≤ 0.0002 := by
      linarith only [(abs_le.mp hh).1,sq_nonneg (x-m)]
    apply (Real.exp_le_exp.mpr hk).trans
    rw [←neg_neg (0.0002:ℝ),Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (-0.0002)]
  have hg := dens_change hp m (x-m)
  rw [add_sub_cancel] at hg
  rw [hg]
  exact mul_le_mul_of_nonneg_right hi (gaussianPDFReal_nonneg ..)

theorem panel_dd (hp : p.σ = 5) {x m : ℝ} (hm : |m| ≤ 50) (hx : |x| ≤ 50)
    (hd : |x-m| ≤ 0.0001) : |deriv (deriv (dens p)) x| ≤ 4.1*dens p m := by
  linarith only [relative_dd hp hx,local_ratio hp hm hd,
    show 0 ≤ dens p m from gaussianPDFReal_nonneg ..]

end Wits.Gaussian.V14.Outer
