/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathSwap
public import WitsBenchmark.TblMesh_T_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

def plane (x t : ℝ) := x^2*(1-t)^2-1+t*(1-t)
def sep (x : ℝ) := plane x (x/5.5)
def testB (x : ℝ) := if x < 0.8 then x^2*(1-x/5.5)^2-1 else sep x

theorem project (x l : ℝ) (hl : 5.5 ≤ l) :
    Wits.Variation.P x (x-l)/l^2 = plane x (x/l) := by
  have : 0 < l := by linarith
  unfold Wits.Variation.P plane
  field_simp
  ring

theorem negative_part (x l : ℝ) (hl : 5.5 ≤ l) :
    -1.02 ≤ Wits.Variation.P x (x-l)/l^2 := by
  have : 0 < l := by linarith
  rw [le_div_iff₀ (by positivity)]
  unfold Wits.Variation.P
  linarith only [sq_nonneg (x*(l-x)+1/2),mul_nonneg
    (by linarith : 0 ≤ l-5.5) (by linarith : 0 ≤ l+5.5)]

theorem parameter_anti {x t r : ℝ} (hx : 0.8 ≤ x) (ht : 0 ≤ t)
    (h : t ≤ r) (hr : r ≤ 1/2) : plane x r ≤ plane x t := by
  have he : 0 ≤ x^2*(2-t-r)-(1-t-r) := by
    have h' : 0.64 ≤ x^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ 2-t-r),ht,h]
  unfold plane
  linarith only [mul_nonneg (sub_nonneg.mpr h) he]

theorem ratio55 (x : ℝ) : x/5.5 = x*2/11 := by ring

theorem test_lower {x l : ℝ} (hl : 5.5 ≤ l) (hx : 0 ≤ x) (hx' : x ≤ 1.8) :
    testB x ≤ Wits.Variation.P x (x-l)/l^2 := by
  rw [project x l hl,testB]
  have ht : 0 ≤ x/l := div_nonneg hx (by linarith)
  have hk : x/l ≤ x/5.5 := div_le_div_of_nonneg_left hx (by norm_num) hl
  have ht' : x/5.5 ≤ 1/2 := by rw [ratio55]; linarith
  split_ifs with he
  · have hw := pow_le_pow_left₀ (by linarith : 0 ≤ 1-x/5.5)
      (by linarith : 1-x/5.5 ≤ 1-x/l) 2
    unfold plane
    linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg x),mul_nonneg ht
      (by linarith : 0 ≤ 1-x/l)]
  · exact parameter_anti (by linarith) ht hk (by linarith)

theorem fixed_increase {x z l : ℝ} (hl : 5.5 ≤ l)
    (hx : 0 ≤ x) (h : x ≤ z) (hz : z ≤ l/2) :
    Wits.Variation.P x (x-l)/l^2 ≤ Wits.Variation.P z (z-l)/l^2 := by
  have h₁ : x*(l-x) ≤ z*(l-z) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ l-x-z)]
  have h₂ := pow_le_pow_left₀ (mul_nonneg hx (by linarith)) h₁ 2
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold Wits.Variation.P
  linarith only [h₁,h₂]

theorem left_line {x : ℝ} (hx : 0.8 ≤ x) (hx' : x ≤ 1.16) :
    1.2*(x-1.16) ≤ sep x := by
  have h₀ := sub_nonneg.mpr hx'
  have h₁ : (1.16-x)^2 ≤ 0.36*(1.16-x) := by nlinarith
  unfold sep plane
  rw [ratio55]
  linarith only [h₀,h₁,pow_nonneg h₀ 3,pow_nonneg h₀ 4]

theorem right_line {x : ℝ} (hx : 1.4 ≤ x) (hx' : x ≤ 1.8) :
    0.278+(x-1.4) ≤ sep x := by
  have h₀ := sub_nonneg.mpr hx
  have h₁ : (x-1.4)^2 ≤ 0.4*(x-1.4) := by nlinarith
  have h₂ : (x-1.4)^3 ≤ 0.4*(x-1.4)^2 := by
    linarith only [mul_le_mul_of_nonneg_right h₁ h₀]
  unfold sep plane
  rw [ratio55]
  linarith only [h₀,h₁,h₂,pow_nonneg h₀ 4]

theorem positive_after {x l : ℝ} (hl : 5.5 ≤ l)
    (hx : 1.4 ≤ x) (he : x ≤ l/2) : 0 < Wits.Variation.P x (x-l)/l^2 :=
  lt_of_lt_of_le (show 0 < testB 1.4 by norm_num [testB,sep,plane])
    ((test_lower hl (by norm_num) (by norm_num)).trans
      (fixed_increase hl (by norm_num) hx he))

end Wits.Gaussian.V13.FixedPath
