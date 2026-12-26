/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFarDensity_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem grid_edge (hz : z ∈ Icc (wall n) (wall (n+1))) :
    40*z ∈ Icc (edge n:ℝ) (edge (n+1):ℝ) := by
  rw [wall_eq,wall_eq]
  exact ⟨mul_le_mul_of_nonneg_left hz.1 (by norm_num),
    mul_le_mul_of_nonneg_left hz.2 (by norm_num)⟩

theorem grid_dist (hz : z ∈ Icc (wall n) (wall (n+1))) : (gap n:ℝ) ≤ |40*z| := by
  obtain ⟨hl,hu⟩ := grid_edge hz
  rw [gap,Nat.cast_min,Nat.cast_natAbs,Nat.cast_natAbs,Int.cast_abs,Int.cast_abs]
  by_cases h : 160 ≤ n
  · have he : (0:ℝ) ≤ edge n := by
      exact_mod_cast (show (0:ℤ) ≤ edge n by rw [edge,Int.ofNat_eq_natCast];omega)
    exact min_le_of_left_le (by rwa [abs_of_nonneg he,abs_of_nonneg (he.trans hl)])
  have he : (edge (n+1):ℝ) ≤ 0 := by
    exact_mod_cast (show edge (n+1) ≤ (0:ℤ) by rw [edge,Int.ofNat_eq_natCast];omega)
  exact min_le_of_right_le (by rwa [abs_of_nonpos he,abs_of_nonpos (hu.trans he),neg_le_neg_iff])

theorem grid_coeff (hz : z ∈ Icc (wall n) (wall (n+1))) : (coeff n:ℝ) ≤ 1600*(z^2-1) := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (grid_dist hz) 2
  rw [sq_abs] at h
  rw [coeff,Int.ofNat_eq_natCast]
  push_cast
  linarith only [h]

theorem top_bound {h : ℝ → ℝ} (hs : limits h a) (hd : d ∈ Icc (knot i) (knot (i+1)))
    (hz : z ∈ Icc (wall n) (wall (n+1))) (hu : i+n+2 ≤ 300) :
    h (a+(d+z))-a ≤ (ceilH (i+n+2-160):ℝ)/10000 := by
  let m := i+n+2-160
  have h1 : m ≤ 140 := by unfold m;omega
  have h2 : (i:ℝ)+n+2 ≤ m+160 := by
    exact_mod_cast (show i+n+2 ≤ m+160 by unfold m;omega)
  have h3 : d+z ≤ knot m := by
    have h4 := hd.2
    have h5 := hz.2
    unfold knot at h4 ⊢
    unfold wall at h5
    push_cast at h4 h5
    linarith only [h4,h5,h2]
  have h6 : knot m ∈ Icc (0:ℝ) 3.5 := by
    unfold knot
    exact ⟨by positivity,by linarith only [show (m:ℝ) ≤ 140 by exact_mod_cast h1]⟩
  exact (sub_le_sub (hs.1 (add_le_add le_rfl h3)) le_rfl).trans
    ((hs.2.1 _ h6).trans (rise_cost m h1))

theorem field_bounds {h : ℝ → ℝ} (hs : limits h a) (hd : d ∈ Icc (knot i) (knot (i+1)))
    (hz : z ∈ Icc (wall n) (wall (n+1))) (hl : 102 ≤ i+n) (hu : i+n+2 ≤ 300) :
    10000*(h (a+d+z)-(a+d)) ∈ Icc (bottom i n:ℝ) (top i n:ℝ) := by
  have h1 : ((min 58 (i+n-102):ℕ):ℝ)+102 ≤ (i:ℝ)+n :=
    by exact_mod_cast (show min 58 (i+n-102)+102 ≤ i+n by omega)
  have h2 := top_bound hs hd hz hu
  have h3 := low_field hs (min 58 (i+n-102)) (y:=d+z) (by
    have h4 := hd.1
    have h5 := hz.1
    unfold knot at h4
    unfold wall at h5
    linarith only [h1,h4,h5])
  rw [add_assoc]
  have h4 := hd.1
  have h5 := hd.2
  unfold knot at h4 h5
  push_cast at h5
  simp only [mem_Icc,bottom,top,Int.ofNat_eq_natCast,Int.cast_sub,Int.cast_neg,
    Int.cast_natCast,Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  constructor <;> linarith only [h2,h3,h4,h5]

end Wits.Gaussian.Local.Low.Far
