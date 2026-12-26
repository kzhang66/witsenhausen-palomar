/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterMass13
public import WitsBenchmark.V14OuterMassLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
open Rows Rows.Thirteen
variable {p : Parameters} {s r : ℝ}

theorem amount (hp : p.σ = 5) (hr : r ≤ 49.4) :
    Q p r-Q p 49.4 = massUnit p * (scaled 49.4 - scaled r) := by
  have hh : p.source.real (Ioc r 49.4) = Q p r - Q p 49.4 := by
    rw [←Ioi_diff_Ioi,measureReal_diff (Ioi_subset_Ioi hr) measurableSet_Ioi]
    rfl
  rw [←hh,←cell_mass hp hr]
  simp [cellLaw,Measure.real]

theorem mills_scaled :
    40002 * (scaled 49.4 - scaled 39.76) < scaled 49.4 - scaled 32.47 := by
  have h₁ := (area_bound (high_checked 13)).2
  have h₂ := (area_bound (low_checked 12)).1
  have h₃ := (area_bound (high_checked 11)).2
  rw [show top 13 = 49400 by decide,
    show areaHigh 13 = 6266570686577501256039096 by decide] at h₁
  rw [show bottom 12 = 39760 by decide,
    show areaLow 12 = 6266570686577489755362297 by decide] at h₂
  rw [show top 11 = 32470 by decide,
    show areaHigh 11 = 6266570686053698994325920 by decide] at h₃
  rw [show coord 49400 = 49.4 by norm_num [coord]] at h₁
  rw [show coord 39760 = 39.76 by norm_num [coord]] at h₂
  rw [show coord 32470 = 32.47 by norm_num [coord]] at h₃
  push_cast at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

theorem mills (hp : p.σ = 5) (hs : s ≤ 32.47) (hr : 39.76 ≤ r) :
    40000 < Q p s/Q p r - 1 := by
  have hh : 40002 * (Q p 39.76-Q p 49.4) < Q p 32.47-Q p 49.4 := by
    rw [amount hp (by norm_num),amount hp (by norm_num : (32.47:ℝ) ≤ 49.4),mul_left_comm]
    exact mul_lt_mul_of_pos_left mills_scaled (massUnit_pos p)
  have h₁ := (div_lt_iff₀ (Q_pos _ _)).mp (Q_small hp)
  have h₂ : Q p 40.99 ≤ Q p 39.76 := measureReal_mono (Ioi_subset_Ioi (by norm_num))
  have h₃ : Q p 32.47 ≤ Q p s := measureReal_mono (Ioi_subset_Ioi hs)
  have h₄ : Q p r ≤ Q p 39.76 := measureReal_mono (Ioi_subset_Ioi hr)
  rw [lt_sub_iff_add_lt,lt_div_iff₀ (Q_pos _ _)]
  linarith only [hh,h₁,h₂,h₃,h₄,Q_pos p 39.76]

theorem price (D g m : ℝ) (hd : 1.9 ≤ D) (hg : 7.40 < g)
    (hm : 0.03832*(g-D)^2 ≤ m) (hu : m ≤ 0.22+0.04*D^2) : 3.25 < D := by
  by_contra! h
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4.15) (by linarith : 4.15 ≤ g-D) 2
  have h₂ := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ D) h 2
  linarith only [h₁,h₂,hm,hu]

end Gap

end Wits.Gaussian.V14.Outer
