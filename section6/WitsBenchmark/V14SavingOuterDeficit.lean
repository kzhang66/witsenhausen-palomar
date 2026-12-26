/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoArithmetic_M
public import WitsBenchmark.V14SavingOuterReserve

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


theorem numerator_drop (hp : p.σ=5) (ha : 10 ≤ a) (hq : 1.2 ≤ q) :
    2 * dens p (a+q) < dens p (a-1.9) := by
  rw [dens_exp hp,dens_exp hp,mul_left_comm]
  have hu : 1 ≤ (-(1/50)*(a-1.9)^2) - (-(1/50)*(a+q)^2) := by
    nlinarith only [ha,hq,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hq),
      sq_nonneg (q-1.2)]
  have hh := lt_of_lt_of_le (show 2 < exp 1 by linarith only [Real.exp_one_gt_d9])
    (exp_le_exp.mpr hu)
  rw [exp_sub,lt_div_iff₀ (exp_pos _)] at hh
  exact mul_lt_mul_of_pos_left hh (div_pos norm_pos (by norm_num))

theorem remaining_mass (hp : p.σ=5) (ha : 10 ≤ a) (hr : 1.9 ≤ a-r) (hq : 1.2 ≤ q) :
    0.5 < 1 - tail p (a+q) / tail p r := by
  have hl := hazard_mono hp (show a-1.9 < a+q by linarith only [hq])
  unfold hazard at hl
  rw [div_lt_div_iff₀ (tpos _ _) (tpos _ _)] at hl
  have h₁ := mul_lt_mul_of_pos_right (numerator_drop hp ha hq) (tpos p (a+q))
  have h₂ : 2 * tail p (a+q) < tail p (a-1.9) := by
    have hh : 0 < dens p (a+q) := by rw [dens_exp hp];exact mul_pos (div_pos norm_pos (by norm_num)) (exp_pos _)
    exact lt_of_mul_lt_mul_left (by linarith only [h₁,hl]) hh.le
  have h₃ : tail p (a-1.9) ≤ tail p r := measureReal_mono (Ioi_subset_Ioi (by linarith only [hr]))
  rw [lt_sub_comm,div_lt_iff₀ (tpos _ _)]
  linarith only [h₂,h₃]

theorem final_deficit (hp : p.σ=5) (ha : 10 ≤ a) (hr : 1.9 ≤ a-r) (hq : 1.2 ≤ q)
    (hy : 1.5 ≤ y) : 3.3 * exp (-(4.2*(1.45+y))) / (1-tail p (a+q)/tail p r) < 0.00004 :=
  further_deficit hy (remaining_mass hp ha hr hq)


end Wits.Gaussian.V14.Geo.OuterTrial
