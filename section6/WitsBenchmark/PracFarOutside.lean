/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFarFrame
public import WitsBenchmark.PracFarCorner_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem unrestricted (hc : 0 < c) (hz : z^2 ≤ c*((z^2-1)/2)) (v : ℝ) :
    5-c ≤ 4+bend z v := by
  apply le_of_mul_le_mul_left _ hc
  unfold bend
  linarith only [sq_nonneg (c-z*v),mul_le_mul_of_nonneg_right hz (sq_nonneg v)]

theorem tail_four (hz : 4 ≤ |z|) (v : ℝ) : 0 ≤ 4+bend z v := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hz 2
  rw [sq_abs] at h
  exact le_trans (by norm_num : (0:ℝ) ≤ 5-5) (unrestricted (by norm_num) (by linarith only [h]) v)

theorem outside_slab (hi : i < 36) (hz : z ∈ Icc (wall n) (wall (n+1)))
    (h : i+n < 102 ∨ 300 < i+n+2) (v : ℝ) :
    (gain i n:ℝ) / (scale:ℝ) ≤ 4+bend z v := by
  have hl : 58 ≤ gap n := by
    unfold gap edge
    simp only [Int.ofNat_eq_natCast]
    omega
  have hg := grid_dist hz
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<40)] at hg
  rw [gain,if_pos h]
  split
  · rename_i h80
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith only [hg,show (80:ℝ) ≤ gap n by exact_mod_cast h80] : (2:ℝ) ≤ |z|) 2
    rw [sq_abs] at h2
    apply le_trans _ (unrestricted (c:=2.67) (by norm_num) (by linarith only [h2]) v)
    norm_num [scale]
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.45)
    (by linarith only [hg,show (58:ℝ) ≤ gap n by exact_mod_cast hl] : (1.45:ℝ) ≤ |z|) 2
  rw [sq_abs] at h2
  apply le_trans _ (unrestricted (c:=3.82) (by norm_num) (by linarith only [h2]) v)
  norm_num [scale]

theorem curve_interior {h : ℝ → ℝ} (hs : limits h a) (hi : i < 36)
    (hd : d ∈ Icc (knot i) (knot (i+1))) (hz : z ∈ Icc (wall n) (wall (n+1))) :
    (gain i n:ℝ) / (scale:ℝ) ≤ 4+bend z (h (a+d+z)-(a+d)) := by
  by_cases ho : i+n < 102 ∨ 300 < i+n+2
  · exact outside_slab hi hz ho _
  rw [gain,if_neg ho,div_le_iff₀ (by norm_num [scale])]
  push_neg at ho
  have h0 := box_floor i n (field_bounds hs hd hz ho.1 ho.2) (grid_edge hz) (grid_coeff hz)
  unfold bend
  norm_num only [scale,Int.cast_ofNat] at h0 ⊢
  linarith only [h0]

end Wits.Gaussian.Local.Low.Far
