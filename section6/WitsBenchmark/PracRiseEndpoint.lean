/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWayHeight
public import WitsBenchmark.PracWayComplete
public import WitsBenchmark.PracHorner

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem score_iff : heightScore c z v ≤ b ↔ v-c ≤ b * exp (v^2/2-v*z) := by
  rw [heightScore,likelihood,show v^2/2-v*z = -(v*z-v^2/2) by ring,Real.exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _)]

theorem negative_end (hw : 0 < w) (hv : v ∈ Icc (0:ℝ) w)
    (hb : b ≤ 0) (hl : -c ≤ b) (hu : heightScore c z w ≤ b) :
    heightScore c z v ≤ b := by
  let y := v/w
  have hy : 0 ≤ y := div_nonneg hv.1 hw.le
  have h1 : 0 ≤ 1-y := sub_nonneg.mpr ((div_le_one hw).mpr hv.2)
  have h2 : y*w=v := div_mul_cancel₀ _ hw.ne'
  have h3 : v^2/2-v*z ≤ (1-y)*0 + y*(w^2/2-w*z) := by
    nlinarith only [mul_nonneg hv.1 (sub_nonneg.mpr hv.2),congrArg (fun m : ℝ => m*w) h2,
      congrArg (fun m : ℝ => m*z) h2]
  have h4 : exp (v^2/2-v*z) ≤ (1-y)*exp 0 + y*exp (w^2/2-w*z) :=
    (Real.exp_le_exp.mpr h3).trans (convexOn_exp.2 (mem_univ _) (mem_univ _) h1 hy (by ring))
  rw [Real.exp_zero] at h4
  rw [score_iff] at hu ⊢
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hu hy,
    mul_le_mul_of_nonneg_left hl h1,h2]) (mul_le_mul_of_nonpos_left h4 hb)

theorem positive_end (hv : v ≤ w) (hc : c ≤ w) (ht : (w-c)*(w-z) ≤ 1) :
    heightScore c z v ≤ heightScore c z w := by
  rw [score_iff,heightScore,likelihood,mul_assoc,← Real.exp_add]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (w*z-w^2/2+(v^2/2-v*z)))
    (sub_nonneg.mpr hc)
  apply le_trans _ h
  have hh := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg (w-v))
  linarith only [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hv),hh]

theorem score_end (hw : 0 < w) (hv : v ∈ Icc (0:ℝ) w) (ht : (w-c)*(w-z) ≤ 1) :
    heightScore c z v ≤ max (-c) (heightScore c z w) := by
  rcases le_total c w with hc|hc
  · exact (positive_end hv.2 hc ht).trans (le_max_right ..)
  apply negative_end hw hv _ (le_max_left ..) (le_max_right ..)
  rw [heightScore,likelihood]
  exact max_le (by linarith only [hc,hw])
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) (Real.exp_pos _).le)

theorem score_ray (ha : a ≤ v) (hl : 0 < l) (hx : x = max a (z+l)) :
    heightScore c z v ≤ exp (x*z-x^2/2+l*(x-c)-1)/l := by
  have hs : (z+l-x)*(v-x) ≤ 0 := by
    rw [hx]
    rcases le_total a (z+l) with h|h
    · rw [max_eq_right h,sub_self,zero_mul]
    rw [max_eq_left h]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr ha)
  rw [heightScore,likelihood,le_div_iff₀ hl]
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (l*(v-c)-1))
    (Real.exp_pos (v*z-v^2/2)).le
  rw [← Real.exp_add] at he
  refine le_trans (le_trans (le_of_eq (by ring)) he) (Real.exp_le_exp.mpr ?_)
  linarith only [hs,sq_nonneg (v-x)]

end Wits.Gaussian.Local.Low.Rise
