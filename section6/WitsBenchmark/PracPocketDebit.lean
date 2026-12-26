/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketBracket

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low Low.Rise Low.Incoming
open Parameters Trace
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} {f : Spec}
variable {i j : ℕ} {q u h : ℤ}

def innerBound (w a b x y : ℝ) :=
  (2*b+2*(-C a)*(2*w))*(x+y)+(-C a)*(x^2+y^2)
def outerBound (a b d x : ℝ) :=
  max (b-min (C a*d) (C b*d)) 0 * x

theorem fee_scale (f : Spec) (i j l n : ℤ) :
    unit (feeInt f i j l n) =
      innerBound (mm f.rad) (mm i) (mm j) (val l) (val n) := by
  unfold unit feeInt innerBound C mm val
  push_cast;ring

theorem face_scale (f : Spec) (i j l : ℤ) :
    unit (faceInt f i j l) =
      outerBound (mm i) (mm j) (micro (lowerArg f j)) (val l) := by
  let s := lowerArg f j
  have h1 (u : ℤ) : C (mm u)*micro s =
      (((u^2-1000000)*s:ℤ):ℝ)/2000000000000 := by
    unfold C mm micro;push_cast;ring
  change unit (max (2*j*1000000000-min ((i^2-1000000)*s) ((j^2-1000000)*s)) 0*l*1000) =
    outerBound (mm i) (mm j) (micro s) (val l)
  rw [outerBound,h1,h1,min_div_div_right (by norm_num : (0:ℝ) ≤ 2000000000000),
    show mm j = ((2*j*1000000000:ℤ):ℝ)/2000000000000 by unfold mm;push_cast;ring,
    ← sub_div,← Int.cast_min,← Int.cast_sub]
  generalize (2*j*1000000000-min ((i^2-1000000)*s) ((j^2-1000000)*s)) = e
  have he : max ((e:ℝ)/2000000000000) 0 = ((max e 0:ℤ):ℝ)/2000000000000 := by
    rw [Int.cast_max,Int.cast_zero,← max_div_div_right (by norm_num),zero_div]
  rw [he]
  unfold val unit;push_cast;ring

theorem C_le (ha : 0 ≤ a) (hb : a ≤ b) : C a ≤ C b := by
  unfold C;linarith only [pow_le_pow_left₀ ha hb 2]

theorem inner_fee (hw : 0 ≤ w) (ha : 0 ≤ a) (hz : a ≤ z) (hz' : z ≤ b) (hb : b ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : x ≤ X) (hY : y ≤ Y) :
    fee w z x + fee w z y ≤ innerBound w a b X Y := by
  have hz0 := ha.trans hz
  have hx0 := hx.trans hX
  have hy0 := hy.trans hY
  have h1 : |C z| ≤ -C a := by
    have hl : C z ≤ 0 := (C_le hz0 (hz'.trans hb)).trans (by norm_num [C])
    rw [abs_of_nonpos hl]
    exact neg_le_neg (C_le ha hz)
  have h2 : 2*z+2*|C z| *(2*w) ≤ 2*b+2*(-C a)*(2*w) := by
    exact add_le_add (mul_le_mul_of_nonneg_left hz' (by norm_num))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity))
  apply le_trans (add_le_add (fee_mono hw hz0 hx hX) (fee_mono hw hz0 hy hY))
  unfold fee innerBound
  linarith only [mul_le_mul_of_nonneg_right h1 (add_nonneg (sq_nonneg X) (sq_nonneg Y)),
    mul_le_mul_of_nonneg_right h2 (add_nonneg hx0 hy0)]

theorem outer_fee (ha : 1 ≤ a) (hz : a ≤ z) (hz' : z ≤ b) (hd : d ≤ D)
    (hx : 0 ≤ x) (hy : x ≤ X) :
    max (z-C z*D) 0*x ≤ outerBound a b d X := by
  have h0 : 0 ≤ C z := le_trans (by norm_num [C] : 0 ≤ C 1) (C_le zero_le_one (ha.trans hz))
  apply mul_le_mul _ hy hx (le_max_right _ _)
  have hm : min (C a*d) (C b*d) ≤ C z*D := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hd h0)
    rcases le_total 0 d with h|h
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_right (C_le (zero_le_one.trans ha) hz) h)
    exact min_le_of_right_le (mul_le_mul_of_nonpos_right
      (C_le (zero_le_one.trans (ha.trans hz)) hz') h)
  exact max_le_max (sub_le_sub hz' hm) le_rfl

end Wits.Gaussian.Local.Scatter.Narrow
