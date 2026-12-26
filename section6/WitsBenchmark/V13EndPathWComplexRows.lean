/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWEnvelope

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}

variable {h : ℝ → ℝ} {z w : ℂ} {R : ℝ}

theorem sharp_factor {e t : ℂ} (force : Bool) (he : ‖e‖ ≤ 92)
    (ht : ‖t‖ ≤ |x|+1.8) :
    ‖integrandFactor force e t‖*5.2 ≤ 60000+x^2*20000 := by
  have hw : |x| ≤ (1+x^2)/2 := by
    nlinarith [sq_nonneg (|x|-1),sq_abs x]
  cases force
  · rw [integrandFactor,if_neg (by decide),norm_pow]
    nlinarith [pow_le_pow_left₀ (norm_nonneg e) he 2,sq_nonneg x]
  · rw [integrandFactor,if_pos rfl,norm_mul]
    have ha := mul_le_mul he (norm_add_le (1:ℂ) (e*t/2)) (norm_nonneg _) (by norm_num)
    rw [norm_one,norm_div,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num] at ha
    linarith [mul_le_mul he ht (norm_nonneg _) (by norm_num),sq_nonneg x]

theorem sharp_integrand (force : Bool) (hh : |h y| ≤ 45)
    (hz : ‖z‖ ≤ 47) (hi : |z.im| ≤ 1.8) :
    ‖integrandC force h z y‖ ≤ polyMajor z.re y := by
  have he : ‖z-(h y:ℂ)‖ ≤ 92 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith
  have ht := (displacement_complex (z:=z) y).trans (add_le_add (le_refl _) hi)
  have hb := sharp_factor force he ht
  have hp : 0 < gauss (y-z.re) := bell_positive _
  have hc : ‖complexPhi (y-z)‖ ≤ gauss (y-z.re)*5.2 := by
    rw [exact_envelope,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
      zero_sub,neg_sq]
    exact mul_le_mul_of_nonneg_left (envelope_scale hi).le hp.le
  rw [integrandC,norm_mul]
  refine (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans ?_
  exact (show _ ≤ _ from by
    unfold polyMajor
    linarith only [mul_le_mul_of_nonneg_left hb hp.le])

theorem response_range (force : Bool) (hh : ∀ y, |h y| ≤ 45)
    (hw : ‖w‖ ≤ 66) (hz : ‖z‖ ≤ 47) (hi : |z.im| ≤ 1.8) :
    ‖responseC force h w z‖ < 10^5 := by
  have ha := (norm_integral_le_of_norm_le (major_integral z.re).1
    (.of_forall fun y => sharp_integrand force (hh y) hz hi)).trans_eq (major_integral z.re).2
  have hd : ‖z-w‖ ≤ 113 := (norm_sub_le _ _).trans ((add_le_add hz hw).trans (by norm_num))
  have hu : ‖if force then z-w else (z-w)^2‖ ≤ 113^2 := by
    split
    · exact hd.trans (by norm_num)
    · rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) hd _
  rw [responseC]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,show ‖(0.04:ℂ)‖ = (0.04:ℝ) by norm_num]
  linarith

theorem complex_coordinate (ht : |θ-pinned| ≤ 0.000000035)
    (hz : ‖z‖ ≤ 3.5) (i : Fin 13) : ‖complexNode (phaseCut θ) i z‖ ≤ 66 := by
  have hc (k) : |phaseCut θ k| ≤ 50 := by
    linarith [(abs_sub_abs_le_abs_sub (phaseCut θ k) (cutRef k)).trans (cut_drift ht k),cut_radius k]
  have hp : 0 < spanW (phaseCut θ) i := width_pos ht i
  have hl : spanW (phaseCut θ) i < 9.04 := (lengths ht i).2
  rw [complexNode]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < spanW (phaseCut θ) i/2),abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ := mul_le_mul (div_le_div_of_nonneg_right hl.le (by norm_num : (0:ℝ)≤2))
    hz (norm_nonneg _) (by norm_num)
  linarith [(abs_add_le _ _).trans (add_le_add (hc i.succ) (hc i.castSucc))]

theorem complex_row_limit (ht : |θ-pinned| ≤ 0.000000035) (hh : ∀ y, |h y| ≤ 45)
    (hz : ‖z‖ ≤ 3.5) (i : Fin 13) (force : Bool) :
    ‖responseC force h (complexNode (phaseCut θ) i z) (signalDisk i θ z)‖ < 10^5 :=
  response_range force hh (complex_coordinate ht hz i) (disk_signal ht hz i).1 (disk_signal ht hz i).2

end Wits.Gaussian.V13.FixedPath
