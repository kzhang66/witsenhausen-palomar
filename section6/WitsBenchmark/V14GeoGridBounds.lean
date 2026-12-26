/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoArrow_M
public import WitsBenchmark.V14GeoInv_M
public import WitsBenchmark.V14GeoMulti_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

theorem precision_pos : 0 < (prec:ℝ) := by exact_mod_cast prec_pos

theorem source_tail (hp : p.σ=5) (n : ℕ) :
    tail p ((n:ℝ)/2000) = TableBound.Q (point (10*n)) := by
  rw [show tail p ((n:ℝ)/2000) = Scatter.Narrow.right p ((n:ℝ)/2000) from rfl,
    Scatter.Narrow.right_eq hp,point,unit]
  push_cast
  ring_nf

theorem source_height (hp : p.σ=5) (n : ℕ) :
    5*dens p ((n:ℝ)/2000) = bell (point (10*n)) := by
  rw [Numbers.source_density hp,bell_eq,Quad.shape,point,unit]
  push_cast
  rw [Real.exp_neg,div_eq_mul_inv]
  ring_nf

theorem bell_upper_pos (n : ℕ) : 0 < bellUpper n := Nat.succ_pos _

theorem obs_loc (n : ℕ) : point (obsScale n) = obs n := by
  unfold point obsScale obs unit
  push_cast
  ring

theorem band_up (hj : j ≤ 168) (n : ℕ) :
    (prec:ℝ)*bell (obs n-gamma ((j:ℝ)/40)) ≤ bandPrice (upperInv j) n := by
  obtain ⟨h1,h2⟩ := inv_safe hj
  have h3 : point (upperInv j) ≤ point (obsScale n) := by
    rw [obs_loc]
    linarith only [h2,obs_lo n]
  have hu : upperInv j ≤ obsScale n := by
    unfold point at h3
    exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right
      (by exact_mod_cast unit_pos : 0 < (unit:ℝ))).mp h3)
  refine le_trans ?_ (bell_bounds (obsScale n-upperInv j)).2
  have he : point (obsScale n-upperInv j) = obs n-point (upperInv j) := by
    rw [← obs_loc,point,point,point,Nat.cast_sub hu,sub_div]
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (bell_order (by linarith only [h2,obs_lo n]) (sub_le_sub_left h1 _)) precision_pos.le

theorem old_up (n : ℕ) :
    (prec:ℝ)*bell (obs n+5.59) ≤ oldPrice n := by
  have he : point (obsScale n+559000) = obs n+5.59 := by
    rw [← obs_loc,point,point,unit]
    push_cast
    ring
  rw [← he]
  exact (bell_bounds _).2

theorem zero_up (n : ℕ) :
    (prec:ℝ)*bell (obs n) ≤ bandPrice 0 n := by
  rw [← obs_loc,bandPrice,Nat.sub_zero]
  exact (bell_bounds _).2

end Wits.Gaussian.V14.Geo
