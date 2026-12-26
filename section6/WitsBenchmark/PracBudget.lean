/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCdf

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters TableBound
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

def signal := flux 4.7 3.067

theorem signal_int : Integrable signal := (flux_mass (by norm_num : (0:ℝ)<4.7) _).1

theorem signal_area : 0.4612 ≤ ∫ y, (Ioi 0).indicator signal y := by
  have hs : 2 ≤ sqrt 4.7 := by apply Real.le_sqrt_of_sq_le;norm_num
  have hs' : sqrt 4.7 ≤ 2.168 := by apply Real.sqrt_le_iff.mpr;norm_num
  have h := cut_bound (by norm_num : (0:ℝ)<4.7)
    (by linarith : 5 ≤ sqrt 4.7 * (3.067-0)) guardQ5
  have he : ((Iic 0).indicator signal)+(Ioi 0).indicator signal = signal := by
    ext y
    by_cases hy : 0 < y
    · simp [hy,not_le.mpr hy]
    simp [hy,le_of_not_gt hy]
  have hi := integral_add (signal_int.indicator (measurableSet_Iic (a := 0)))
    (signal_int.indicator (measurableSet_Ioi (a := 0)))
  change (∫ y, (((Iic 0).indicator signal)+(Ioi 0).indicator signal) y) = _ at hi
  rw [he,show (∫ y, signal y) = (sqrt 4.7)⁻¹ from (flux_mass (by norm_num) _).2] at hi
  have hx : 0.46124 ≤ (sqrt 4.7)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity)]
    linarith only [hs']
  unfold signal at *
  linarith only [hi,h,hx]

theorem load_limit : exp (exponent 4.7 0 3.067) ≤ 193.1 := by
  apply le_trans (ex_bound (by norm_num [exponent]) (by norm_num [exponent]))
  norm_num [ex,exponent]

theorem spread_limit (hl : 4 ≤ d) (hu : d ≤ 5.2) :
    exp (exponent 4.7 d 3.067) ≤ 1.628*(5.2-d)*5/6+12.753*(d-4)*5/6 := by
  have h1 : exp (exponent 4.7 4 3.067) ≤ 1.628 := by
    apply le_trans (ex_bound (by norm_num [exponent]) (by norm_num [exponent]))
    norm_num [ex,exponent]
  have h2 : exp (exponent 4.7 5.2 3.067) ≤ 12.753 := by
    apply le_trans (ex_bound (by norm_num [exponent]) (by norm_num [exponent]))
    norm_num [ex,exponent]
  have ha : 0 ≤ (5.2-d)*5/6 := by linarith
  have hb : 0 ≤ (d-4)*5/6 := by linarith
  have hc := convex_exp ha hb (by ring) (4.7/(2*4.7-1)) ((3.067-4)^2) ((3.067-5.2)^2)
  refine le_trans (Real.exp_le_exp.mpr ?_) (hc.trans ?_)
  · unfold exponent
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  unfold exponent at *
  linarith only [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left h2 hb]

theorem slope_floor : 2.898 ≤ sqrt (2*4.7-1) := by apply Real.le_sqrt_of_sq_le;norm_num

theorem signal_cost (hl : 4 ≤ d) (hu : d ≤ 5.2) :
    (∫ z, signal z ^ 2 / φ d z) ≤
      (1.628*(5.2-d)*5/6+12.753*(d-4)*5/6)/2.898 := by
  unfold signal
  rw [(squared_mass (by norm_num : (0:ℝ)<2*4.7-1) d 3.067).2,
    ← div_eq_mul_inv]
  exact div_le_div₀ ((Real.exp_pos _).le.trans (spread_limit hl hu)) (spread_limit hl hu)
    (by norm_num) slope_floor

end Wits.Gaussian.Local.Low
