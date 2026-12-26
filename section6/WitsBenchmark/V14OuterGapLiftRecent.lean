/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftMax
public import WitsBenchmark.V14OuterGapCrossC8_M
public import WitsBenchmark.V14OuterExcess
public import WitsBenchmark.V14OuterEnvelope

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {p : Parameters} {r w y x u : ℝ} {T h : ℝ → ℝ}

structure Initial (p : Parameters) (T h : ℝ → ℝ) (r u : ℝ) : Prop where
  policy : Remote.Policy p T h
  scale : p.σ = 5
  cut : 39.76 ≤ r
  first : Opt (p.k^2) (R h) r u
  trace : R h u < 0.22
  near : ∀ x ∈ Ioc r (r+3.25), T x ≤ u+0.074*(x-r)

theorem hazard (hp : p.σ = 5) (hr : 39.76 ≤ r) (hx : 0 ≤ x) :
    Q p (r+x) / Q p r ≤ Real.exp (-1.58*x) := by
  rw [div_le_iff₀ (Q_pos p r)]
  apply (Cross.translation hp hx r).trans
  apply mul_le_mul_of_nonneg_right _ (Q_pos _ _).le
  apply Real.exp_le_exp.mpr
  unfold Cross.exponent
  linarith only [mul_le_mul_of_nonneg_right hr hx,hx,sq_nonneg x]

theorem small : Real.exp (-1.58*3.25) < 0.006 := by
  have he := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5
  rw [←Real.exp_nat_mul,mul_one] at he
  push_cast at he
  have hh := mul_le_mul he (Real.add_one_le_exp 0.135) (by norm_num) (Real.exp_pos _).le
  rw [←Real.exp_add] at hh
  rw [show (-1.58:ℝ)*3.25 = -(5+0.135) by norm_num,Real.exp_neg,
    inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
  linarith only [hh]

theorem outside (hp : p.σ = 5) (hr : 39.76 ≤ r) :
    Q p (r+3.25) < 0.006 * Q p r :=
  (div_lt_iff₀ (Q_pos _ _)).mp ((hazard hp hr (by norm_num : (0:ℝ) ≤ 3.25)).trans_lt small)

theorem inside (hp : p.σ = 5) (hr : 39.76 ≤ r) :
    0.994 * Q p r ≤ p.source.real (Ioc r (r+3.25)) ∧
    p.source.real (Ioc r (r+3.25)) ≤ Q p r := by
  have he : p.source.real (Ioc r (r+3.25)) = Q p r-Q p (r+3.25) := by
    rw [←Ioi_diff_Ioi,measureReal_diff (Ioi_subset_Ioi (by linarith)) measurableSet_Ioi]
    rfl
  rw [he]
  constructor <;> linarith only [outside hp hr,Q_pos p (r+3.25)]

theorem short_mean (hp : p.σ = 5) (hr : 39.76 ≤ r) :
    0.074 * (∫ x in Ioc r (r+3.25), x-r ∂p.source) ≤ 0.047 * Q p r := by
  have hh := gaussian_excess hp (by linarith : 0 < r) (by linarith : r ≤ r+3.25)
  have hp₀ : 0 < r := by linarith
  have ht : 25/r ≤ 1/1.58 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)];linarith
  have hu := hh.trans (mul_le_mul (inside hp hr).2 ht (by positivity) (Q_pos _ _).le)
  linarith only [hu,Q_pos p r]

theorem near_weight {j : ℝ} (hj : j ∈ Icc (0:ℝ) 0.241) (y : ℝ) :
    Real.exp (-(0.241*max (-y) 0+0.241^2/2)) ≤ likelihood j y ∧
    likelihood j y ≤ Real.exp (0.241*max y 0) := by
  unfold likelihood
  rw [Real.exp_le_exp,Real.exp_le_exp]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (le_max_left (-y) 0) hj.1,
      mul_le_mul_of_nonneg_right hj.2 (by positivity : 0 ≤ max (-y) 0),pow_le_pow_left₀ hj.1 hj.2 2]
  · linarith only [mul_le_mul_of_nonneg_left (le_max_left y 0) hj.1,
      mul_le_mul_of_nonneg_right hj.2 (by positivity : 0 ≤ max y 0),sq_nonneg j]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
