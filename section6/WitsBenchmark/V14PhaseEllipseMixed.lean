/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseCell
public import WitsBenchmark.V13EndPathZConstants

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ : ℝ} {w v : Fin 14 → ℝ}

def mixedSignal (θ : ℝ) (v w : Fin 14 → ℝ) (i : Fin 13) (z : ℂ) :=
  signalDisk i θ (localCoordinate θ v i z) + (lifted w i:ℂ)

theorem mixed_real (θ : ℝ) (v w : Fin 14 → ℝ) (i : Fin 13) (x : ℝ) :
    mixedSignal θ v w i x = (raised θ w i (pointW (displaced θ v) i x):ℂ) := by
  have hh := real_signal (θ:=θ) (v:=v) i x
  rw [signal,raised,Complex.ofReal_add,add_left_inj] at hh
  rw [mixedSignal,hh,raised,Complex.ofReal_add]

theorem mixed_diff (θ : ℝ) (v w : Fin 14 → ℝ) (i : Fin 13) :
    Differentiable ℂ (mixedSignal θ v w i) := by
  have hs : Differentiable ℂ (signalDisk i θ) :=
    fun z => (signal_calculus i θ z).2.2.1.differentiableAt
  unfold mixedSignal localCoordinate back complexNode
  fun_prop

theorem mixed_limit (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hw : ∀ j, |w j| ≤ 0.002) (i : Fin 13) (t : ℝ) :
    ‖mixedSignal θ v w i (jouk (circle6 t)) - (phaseCenter θ i:ℂ)‖ < 1.81 ∧
    ‖mixedSignal θ v w i (jouk (circle6 t))‖ ≤ 47 ∧
    |(mixedSignal θ v w i (jouk (circle6 t))).im| ≤ 1.81 := by
  let U := mixedSignal θ v w i (jouk (circle6 t))
  let a := phaseCenter θ i
  have hz := (mapped_geometry ht hv i t).1
  have hh := (analytic_cell (disk_real (ht.trans (by norm_num))) (hz.le.trans (by norm_num)) i).1
  rw [indexU,original_extension] at hh
  change ‖signalDisk i θ (localCoordinate θ v i (jouk (circle6 t)))-(a:ℂ)‖ < 1.8 at hh
  have he : ‖U-(a:ℂ)‖ < 1.81 := by
    unfold U mixedSignal
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hh,lift_size hw i]
  have ha := center_drift ht i
  rw [←center_zero] at ha
  have h₁ : |a| ≤ 45 := by
    unfold a
    linarith only [(abs_sub_abs_le_abs_sub (phaseCenter θ i) (phaseCenter pinned i)).trans ha,
      (amplitude_start i).1]
  have hd := norm_add_le (U-(a:ℂ)) (a:ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at hd
  have hi := (Complex.abs_im_le_norm _).trans he.le
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at hi
  exact ⟨he,hd.trans (by linarith only [he,h₁]),hi⟩

theorem source_cap (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) (t : ℝ) :
    ‖complexSource (displaced θ v) i (jouk (circle6 t))‖ < 10^4 := by
  let x := complexNode (displaced θ v) i (jouk (circle6 t))
  have hi : |x.im| < 13.3 := (mapped_geometry ht hv i t).2.2.1
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hi.le 2
  rw [sq_abs] at h₁
  have he : Real.exp (-((x.re^2-x.im^2)/50)) ≤ 81 := by
    refine (Real.exp_le_exp.mpr (by linarith only [h₁,sq_nonneg x.re] :
      -((x.re^2-x.im^2)/50) ≤ 4)).trans ?_
    rw [show (4:ℝ)=(4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le
      (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3) 4).trans (by norm_num)
  have hp := norm_pos
  have hm := mul_le_mul (show unitFactor/5 ≤ 0.08 by linarith only [density_limit]) he
    (Real.exp_pos _).le (by norm_num)
  rw [source_modulus ht hv,sourceEnvelope]
  exact (mul_le_mul (show spanW (displaced θ v) i/2 ≤ 4.53 by
    linarith only [mapped_span ht hv i]) hm (by positivity) (by norm_num)).trans_lt (by norm_num)

end Ellipse

end Wits.Gaussian.V14.Phase
