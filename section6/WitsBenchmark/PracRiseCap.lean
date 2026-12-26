/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRiseCosts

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

theorem end_point (hw : 0 < w) (hv : v ∈ Icc (0:ℝ) w)
    (h : c ≤ w → (w-c)*(w-z) ≤ 1) :
    heightScore c z v ≤ max (-c) (heightScore c z w) := by
  rcases le_total c w with h1|h1
  · exact score_end hw hv (h h1)
  exact negative_end hw hv (max_le (by linarith only [hw,h1])
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (Real.exp_pos _).le))
    (le_max_left ..) (le_max_right ..)

theorem front (hz : -40000 ≤ a₁ ∧ a₁ ≤ 40000)
    (hh : 0 < a₃) (hc : 0 ≤ a₂)
    (hn : ¬ (a₂ ≤ a₃ ∧ 100000000 < (a₃-a₂)*(a₃-a₁)))
    (hv : v ∈ Icc (0:ℝ) (read a₃)) (hb : 0 < U.base)
    (hi : 0 ≤ a₅) (hj : 0 ≤ a₆) (hs : s ∈ Icc (read a₅) (read a₆)) :
    kernel (read U.base) s * heightScore (read a₂) (read a₁) v ≤
      val (capR a₁ a₂ a₃ (offset U a₅) (offset U a₆)) := by
  have h1 : read a₂ ≤ read a₃ → (read a₃-read a₂)*(read a₃-read a₁) ≤ 1 := by
    intro h
    have hs' : (a₃-a₂)*(a₃-a₁) ≤ 100000000 :=
      le_of_not_gt (fun h' => hn ⟨read_le.mp h,h'⟩)
    have h' : ((a₃:ℝ)-a₂)*((a₃:ℝ)-a₁) ≤ 100000000 := by exact_mod_cast hs'
    unfold read
    linarith only [h']
  have h2 := end_point (read_pos.mpr hh) hv h1
  have h3 : 0 ≤ read a₅ := by unfold read;positivity
  have h4 := (kernel_pos (read U.base) s).le
  have h5 := kernel_drop (read_pos.mpr hb).le (h3.trans hs.1) hs.2
  have h6 := kernel_drop (read_pos.mpr hb).le h3 hs.1
  rw [capR,val_max,mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right h2 h4)
  rw [max_mul_of_nonneg _ _ h4]
  apply max_le_max
  · have ht := ceiling_exp (a₂:=a₂) (offset_pos hb hj)
    rw [exp_offset] at ht
    exact le_trans (mul_le_mul_of_nonpos_left h5 (by unfold read;exact neg_nonpos.mpr (by positivity))) ht
  split
  next h =>
    have ht := top_exp (a₂:=a₂) (a₃:=a₃) hz (offset_pos hb hj)
    rw [exp_offset] at ht
    exact le_trans (mul_le_mul_of_nonpos_left h5
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (read_le.mpr h.le)) (Real.exp_pos _).le)) ht
  next h =>
    have ht := top_exp (a₂:=a₂) (a₃:=a₃) hz (offset_pos hb hi)
    rw [exp_offset] at ht
    exact le_trans (mul_le_mul_of_nonneg_left h6
      (mul_nonneg (sub_nonneg.mpr (read_le.mpr (le_of_not_gt h))) (Real.exp_pos _).le)) ht

end Wits.Gaussian.Local.Low.Rise
