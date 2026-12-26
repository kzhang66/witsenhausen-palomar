/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixQuadratic_M
public import WitsBenchmark.V14BridgePairBin

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {x y z p q r s : ℝ} {i : Bool}
theorem compare_pdf (h : |x-p| ≤ |y-q|) : φ q y ≤ φ p x := by
  simp only [φ,gaussianPDFReal_def,NNReal.coe_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (neg_le_neg (sq_le_sq.mpr h)) (by positivity)

theorem near_drop (hx : 38 ≤ x) (hxy : x ≤ y) : nearDensity y ≤ nearDensity x := by
  unfold nearDensity
  split
  · next hy =>
    rw [if_pos (hxy.trans hy)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply compare_pdf
    rw [abs_of_nonneg (by linarith : 0 ≤ x-35.898),abs_of_nonneg (by linarith : 0 ≤ y-35.898)]
    exact sub_le_sub_right hxy _
  exact near_pos _

theorem far_rise (i : Bool) (hxy : x ≤ y) (hy : y < 44.59) :
    farUpper (rates i) x ≤ farUpper (rates i) y := by
  have ha : 44.59 ≤ (rates i).l := by cases i <;> norm_num [rates]
  unfold farUpper
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (rates_ok i).2.2.1.le (rates_ok i).2.1.le)
  apply compare_pdf
  rw [abs_of_nonpos (by linarith : y - (rates i).l ≤ 0),abs_of_nonpos (by linarith : x - (rates i).l ≤ 0)]
  exact neg_le_neg (sub_le_sub_right hxy _)

theorem ratio_order (hp : 0 ≤ p) (hq : p ≤ q) (hr : 0 < r) (hs : r ≤ s) :
    p/(p+s) ≤ q/(q+r) := by
  rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos hp (hr.trans_le hs))
    (add_pos_of_nonneg_of_pos (hp.trans hq) hr)]
  linarith only [mul_le_mul hq hs hr.le (hp.trans hq)]

theorem mean_rise (i : Bool) (hx : 38 ≤ x) (hxy : x ≤ y) :
    upperMean (rates i) x ≤ upperMean (rates i) y := by
  obtain ⟨_,hm,hb,_,_,hh,hg⟩ := rates_ok i
  have ht (a : ℝ) : 0 < farUpper (rates i) a := mul_pos (mul_pos hb hm) (phi_pos _ _)
  unfold upperMean
  by_cases h : y < 44.59
  · rw [if_pos h,if_pos (hxy.trans_lt h),sub_le_sub_iff_left, mul_div_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (ratio_order (near_pos _) (near_drop hx hxy) (ht _)
      (far_rise i hxy h)) (sub_nonneg.mpr hh)
  rw [if_neg h]
  split
  · apply le_trans (sub_le_self _ (div_nonneg
      (mul_nonneg (sub_nonneg.mpr hh) (near_pos _)) (add_nonneg (near_pos _) (ht _).le)))
    split
    · exact le_rfl
    exact hg
  split <;> split <;> first | exact le_rfl | exact hg | linarith

def floor (a : Params) (z : ℝ) :=
  a.A * min (φ a.l z) (φ a.u (z-0.002)) + nearDensity z

theorem floor_positive (i : Bool) (z : ℝ) : 0 < floor (rates i) z :=
  add_pos_of_pos_of_nonneg (mul_pos (rates_ok i).1 (lt_min (phi_pos ..) (phi_pos ..))) (near_pos _)

theorem floor_kernel (ha : p ≤ r) (hb : r ≤ q)
    (hx : z-0.002 ≤ x) (hy : x ≤ z) :
    min (φ p z) (φ q (z-0.002)) ≤ φ r x := by
  rcases le_total r x with h | h
  · apply le_trans (min_le_left ..)
    apply compare_pdf
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (by linarith : 0 ≤ z-p)]
    linarith only [ha,hy]
  apply le_trans (min_le_right ..)
  apply compare_pdf
  rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (by linarith : z-0.002-q ≤ 0)]
  linarith only [hb,hx]

theorem floor_lower (i : Bool) (hx : 38 ≤ x) (hz : x ∈ Icc (z-0.002) z) :
    floor (rates i) z ≤ lowerDensity (rates i) x := by
  have hu := (rates_ok i).2.2.2.1
  exact add_le_add (mul_le_mul_of_nonneg_left (le_min (floor_kernel le_rfl hu hz.1 hz.2)
    (floor_kernel hu le_rfl hz.1 hz.2)) (rates_ok i).1.le) (near_drop hx hz.2)
end Wits.Gaussian.V14.RayProof.Midpoint
