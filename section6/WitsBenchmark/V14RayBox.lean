/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayLowFalse_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
open Parameters Reference Central Outer Signal Packet Source Allocation
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t y : ℝ} {j : Bin} {n r k m : ℕ} {i : Bool}

namespace Box
variable {a b l r v w d : ℕ} {u z : ℝ}

def spread (a b l r : ℕ) := max (r-a) (b-l)
def floorCode (l r : ℕ) :=
  10^13 * (33800000000 * smallQuick (spread 446058 446115 l r)) / (1000 * Rule.S)
def subtotal (a b l r w : ℕ) :=
  harmCode (normalQuick (spread a b l r)) (floorCode l r) w * (10000*a-4464310000)^2

theorem coord_add (a b : ℕ) : coord (a+b) = coord a + coord b := by
  rw [coord,coord,coord,Nat.cast_add,add_div]

theorem coord_mono (h : a ≤ b) : coord a ≤ coord b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem bound_gap (hv : u ∈ Icc (coord a) (coord b)) (hz : z ∈ Icc (coord l) (coord r)) :
    |z-u| ≤ coord (spread a b l r) := by
  have ha := coord_mono (show r ≤ a + spread a b l r by unfold spread; omega)
  have hb := coord_mono (show b ≤ l + spread a b l r by unfold spread; omega)
  rw [coord_add] at ha hb
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hz.1,hz.2,hv.1,hv.2]

theorem lower_normal (h : |z-u| ≤ coord d) : unit (smallQuick d) ≤ φ u z := by
  rw [smallQuick_eq]
  have hn := small_le (x:=0) (y:=coord d) (n:=d) (by rw [sub_zero];rfl)
  refine hn.trans ?_
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he
  simp only [φ,gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [he])) (by positivity)

theorem lower_core {c : ℝ} (hc : c ∈ Icc (coord 446058) (coord 446115))
    (hz : z ∈ Icc (coord l) (coord r)) (i : Bool) :
    (floorCode l r:ℝ)/10^36 ≤ (rates i).A * φ c z := by
  have h := rescale (33800000000 * smallQuick (spread 446058 446115 l r))
  rw [u_mul] at h
  have ha : 3.38e-16 ≤ (rates i).A := by cases i <;> norm_num [rates]
  have hs := lower_normal (bound_gap hc hz)
  have hg := mul_le_mul ha hs (by exact unit_nonneg _) (rates_ok i).1.le
  rw [floorCode,div_le_iff₀ (by norm_num : (0:ℝ)<10^36)]
  push_cast at h
  linarith only [h,hg]

theorem loc_l (i : Bool) : (rates i).l ∈ Icc (coord 446058) (coord 446115) := by
  cases i <;> norm_num [rates,coord,mem_Icc]

theorem loc_u (i : Bool) : (rates i).u ∈ Icc (coord 446058) (coord 446115) := by
  cases i <;> norm_num [rates,coord,mem_Icc]

theorem mean_cap (i : Bool) : (rates i).G ≤ 44.6431 := by
  cases i <;> norm_num [rates]

theorem cap_upper (i : Bool) (z : ℝ) : upperMean (rates i) z ≤ 44.6431 := by
  have ha := (rates_ok i).2.2.2.2.2.2
  refine le_trans ?_ (mean_cap i)
  unfold upperMean
  split_ifs
  · refine le_trans (sub_le_self _ ?_) ha
    have hf : 0 < farUpper (rates i) z :=
      mul_pos (mul_pos (rates_ok i).2.2.1 (rates_ok i).2.1) (phi_pos ..)
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (rates_ok i).2.2.2.2.2.1) (near_pos _))
      (add_nonneg (near_pos _) hf.le)
  · exact ha
  exact le_rfl

theorem subtotal_le (hv : u ∈ Icc (coord a) (coord b)) (hz : z ∈ Icc (coord l) (coord r))
    (hy : 0 < y) (hp : (floorCode l r:ℝ)/10^36 ≤ y) (hx : x ≤ 44.6431)
    (ht : 0 ≤ t) (hw : t ≤ (w:ℝ)/10^33) :
    (subtotal a b l r w:ℝ)/10^29 ≤ rate (φ u z) y t * (max 0 (u-x))^2 := by
  have ha := code_le (spread a b l r)
  rw [←smallQuick_eq] at ha
  have he : (normalQuick (spread a b l r):ℝ)/10^13 ≤ φ u z :=
    ha.trans (lower_normal (bound_gap hv hz))
  have hh := (raw_le _ _ w (phi_pos ..) hy he hp).trans (rate_down hy (phi_pos ..) ht hw)
  have hd : (↑(10000*a-4464310000:ℕ):ℝ)/10^8 ≤ max 0 (u-x) := by
    rcases le_total 4464310000 (10000*a) with h|h
    · rw [Nat.cast_sub h]
      push_cast
      refine le_trans ?_ (le_max_right _ _)
      have hb := hv.1
      unfold coord at hb
      linarith only [hx,hb]
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div]
    exact le_max_left _ _
  refine le_trans ?_ (mul_le_mul hh (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hd 2)
    (sq_nonneg _) (le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hh))
  unfold subtotal
  push_cast
  exact le_of_eq (by ring)
end Box
end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Integer
