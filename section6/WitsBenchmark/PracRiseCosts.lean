/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRiseRound_M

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

variable {a₁ a₂ a₃ a₄ a₅ a₆ : ℤ} {U : Band} {W : Attempt}

theorem ray_cost (h : 0 < a₃) (hx : peak a₁ a₂ a₃ a₄ ≤ 12*den)
    (hv : read a₄ ≤ v) (hu : 0 ≤ point a₅) :
    exp (-point a₅)*heightScore (read a₂) (read a₁) v ≤ val (ray a₁ a₂ a₃ a₄ a₅) := by
  have h1 : point (peak a₁ a₂ a₃ a₄) ≤ 12 := by
    unfold point
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast hx
  have he := round_upper (m₀:=10000) (q:=peak a₁ a₂ a₃ a₄ - a₅) h
    (by rw [point_sub];linarith only [h1,hu])
  rw [point_sub,sub_eq_add_neg,Real.exp_add,peak_eq] at he
  apply le_trans (mul_le_mul_of_nonneg_left (score_ray hv (read_pos.mpr h) rfl)
    (Real.exp_pos (-point a₅)).le)
  refine le_trans (le_of_eq ?_) he
  rw [show read a₃ = (a₃:ℝ)/10000 by rfl]
  push_cast;ring

theorem ray_cover (h : 0 < a₃) (hx : peak a₁ a₂ a₃ a₄ ≤ 12*den)
    (hv : read a₄ ≤ v) (hb : 0 < U.base) (hi : 0 ≤ a₅) (hs : read a₅ ≤ s) :
    kernel (read U.base) s*heightScore (read a₂) (read a₁) v ≤
      val (ray a₁ a₂ a₃ a₄ (offset U a₅)) := by
  have he := ray_cost h hx (v:=max (read a₄) (read a₂)) (le_max_left ..) (offset_pos hb hi)
  by_cases hn : 0 ≤ heightScore (read a₂) (read a₁) v
  · exact le_trans (mul_le_mul_of_nonneg_right (kernel_bound hb hi hs) hn)
      (ray_cost h hx hv (offset_pos hb hi))
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (kernel_pos ..).le (le_of_not_ge hn))
    (le_trans (mul_nonneg (Real.exp_pos _).le
      (show 0 ≤ heightScore (read a₂) (read a₁) (max (read a₄) (read a₂)) from
        mul_nonneg (sub_nonneg.mpr (le_max_right ..)) (Real.exp_pos _).le)) he)

theorem ceiling_exp (hi : 0 ≤ point a₅) :
    -read a₂ * exp (-point a₅) ≤ val (roundTop (-a₂) 10000 (-a₅)) := by
  have he : point (-a₅) = -point a₅ := by simp [point,neg_div]
  have h1 := round_upper (m₀:=-a₂) (q:=-a₅) (by decide : (0:ℤ)<10000) (by rw [he];linarith only [hi])
  rw [he,Int.cast_neg,Int.cast_ofNat,neg_div] at h1
  exact h1

theorem top_exp (hz : -40000 ≤ a₁ ∧ a₁ ≤ 40000) (hi : 0 ≤ point a₅) :
    heightScore (read a₂) (read a₁) (read a₃)*exp (-point a₅) ≤
      val (roundTop (a₃-a₂) 10000 (arg a₁ a₂ a₃-a₅)) := by
  have hx : read a₁ ∈ Icc (-4:ℝ) 4 := by
    unfold read
    constructor <;> linarith only [show (-40000:ℝ) ≤ a₁ by exact_mod_cast hz.1,
      show (a₁:ℝ) ≤ 40000 by exact_mod_cast hz.2]
  have he := round_upper (m₀:=a₃-a₂) (q:=arg a₁ a₂ a₃-a₅) (by decide : (0:ℤ)<10000)
    (by rw [point_sub,arg_eq];linarith only [hi,sq_nonneg (read a₁-read a₃),
      mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)])
  rw [point_sub,sub_eq_add_neg (point _),Real.exp_add,arg_eq,Int.cast_sub,Int.cast_ofNat,sub_div] at he
  rw [heightScore,likelihood,mul_assoc]
  exact he

end Wits.Gaussian.Local.Low.Rise
