/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreStation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference
set_option maxHeartbeats 3000000
variable {T h : ℝ → ℝ} {v r c u y b a : ℝ}

def Incumbent (h : ℝ → ℝ) := row 0.04 (R h) 49.4 44.864 < 0.9408

theorem row_ceiling (e : Exit T h c u r v) (ht : Incumbent h) (hr : r ≤ b) :
    row 0.04 (R h) r v < 0.9408-0.04*((49.4-44.864)^2-(b-44.864)^2) := by
  have hx := e.best 44.864
  have hc : 0 ≤ r-44.864 := by linarith only [e.where_at.1]
  have hs := pow_le_pow_left₀ hc (sub_le_sub_right hr 44.864) 2
  unfold Incumbent at ht
  unfold row at ht hx ⊢
  linarith only [ht,hx,hs]

theorem impossible (e : Exit T h c u r v) (ht : Incumbent h) (hr : r ≤ b)
    (hy : y ≤ v) (hg : b ≤ y) (ha : a ≤ R h v)
    (hc : 0.9408-0.04*((49.4-44.864)^2-(b-44.864)^2) ≤ 0.04*(y-b)^2+a) : False := by
  have hx := row_ceiling e ht hr
  unfold row at hx
  linarith only [ha,hx,hc,pow_le_pow_left₀ (sub_nonneg.mpr hg) (sub_le_sub hy hr) 2]

theorem effort_cap (e : Exit T h c u r v) (ht : Incumbent h) :
    v-r < 4.9 := by
  have hx := row_ceiling e ht e.where_at.2.le
  have hr : 0 ≤ R h v := integral_nonneg fun _ => sq_nonneg _
  unfold row at hx
  by_contra! hh
  linarith only [hr,hx,pow_le_pow_left₀ (by norm_num) hh 2]

end Wits.Gaussian.V14.Inward.Reach
