/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseMoved
public import WitsBenchmark.V14PhaseEllipseLikelihood
public import WitsBenchmark.V13EndPathWResponse
public import WitsBenchmark.V13EndPathKMeasurable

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

variable {θ y : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

def sourceIntegral (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (f : ℝ → ℝ) :=
  ∫ x in displaced θ v i.castSucc..displaced θ v i.succ, sourcePdf x * f (raised θ v i x)

def sourceDensity (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (y : ℝ) :=
  sourceIntegral θ v i (fun u => gauss (y-u))

def complexLikelihood (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (y : ℝ) (z : ℂ) :=
  complexSource (displaced θ v) i z * complexPhi ((y:ℂ)-signal θ v i z)

theorem cut_bound (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (k : Fin 14) : |displaced θ v k| ≤ 50 := by
  have hh := (abs_add_le (displaced θ v k-cutRef k) (cutRef k)).trans
    (add_le_add (cut_displacement ht hv k) (cut_radius k))
  rw [sub_add_cancel] at hh
  exact hh.trans (by norm_num)

theorem moved_width (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) : 6.57 < spanW (displaced θ v) i := by
  have hh := (lengths ht i).1
  unfold phaseLength at hh
  unfold spanW displaced
  linarith only [hh,(abs_le.mp (hv i.castSucc)).2,(abs_le.mp (hv i.succ)).1]

theorem signal_diff (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) :
    Differentiable ℂ (signal θ v i) := by
  have hs : Differentiable ℂ (signalDisk i θ) :=
    fun z => (signal_calculus i θ z).2.2.1.differentiableAt
  unfold signal localCoordinate back complexNode
  fun_prop

theorem likelihood_diff (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (y : ℝ) :
    Differentiable ℂ (complexLikelihood θ v i y) := by
  have hs := signal_diff θ v i
  unfold complexLikelihood complexSource complexNode complexPhi
  fun_prop

theorem source_modulus (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) (z : ℂ) :
    ‖complexSource (displaced θ v) i z‖ =
    spanW (displaced θ v) i/2 * sourceEnvelope (complexNode (displaced θ v) i z) := by
  have hp : 0 < spanW (displaced θ v) i := lt_trans (by norm_num) (moved_width ht hv i)
  have := norm_pos
  rw [complexSource,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    Complex.norm_exp,sourceEnvelope,mul_assoc]
  rw [Complex.neg_re,show (50:ℂ)=((50:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
    pow_two,Complex.mul_re]
  simp only [pow_two]

theorem kernel_modulus (y : ℝ) (U : ℂ) :
    ‖complexPhi ((y:ℂ)-U)‖ = kernelEnvelope y U := by
  simp only [exact_envelope,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_sub,neg_sq,kernelEnvelope]

/-- V14, lines 7194–7197. The likelihood and moved source Jacobian are
compared with the density of the same individual cell. -/
theorem relative_likelihood (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (hy : |y-phaseCenter θ i| ≤ 29) (t : ℝ) :
    ‖complexLikelihood θ v i y (jouk (circle6 t))‖ <
      Real.exp 88 * sourceDensity θ v i y := by
  obtain ⟨_,hu,hi,h₁,h₂⟩ := mapped_geometry ht hv i t
  have h₃ := moved_width ht hv i
  have h₄ := mapped_span ht hv i
  unfold spanW at h₃ h₄
  rw [complexLikelihood,norm_mul,source_modulus ht hv,kernel_modulus]
  exact integrated_compare (real_continuous θ v i)
    (abs_le.mp (cut_bound ht hv i.castSucc)).1 (abs_le.mp (cut_bound ht hv i.succ)).2
    (by linarith only [h₃]) (by linarith only [h₄]) ⟨h₁.le,h₂.le⟩ hi.le hy hu.le
    (fun _ hx => (raised_band ht hv hx).2.le)

theorem moved_change (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) (f : ℝ → ℝ) :
    sourceIntegral θ v i f = referenceW (fun t =>
      sourceW (displaced θ v) i t * f (raised θ v i (pointW (displaced θ v) i t))) := by
  let a := spanW (displaced θ v) i / 2
  let b := (displaced θ v i.succ+displaced θ v i.castSucc)/2
  let g := fun x => sourcePdf x*f (raised θ v i x)
  have hp : 0 < spanW (displaced θ v) i := lt_trans (by norm_num) (moved_width ht hv i)
  have hh : a ≠ 0 := by unfold a;positivity
  have h₁ : a*(-1)+b = displaced θ v i.castSucc := by unfold a b spanW;ring
  have h₂ : a*1+b = displaced θ v i.succ := by unfold a b spanW;ring
  have he : (∫ t in (-1:ℝ)..1, a*g (a*t+b)) =
      ∫ x in displaced θ v i.castSucc..displaced θ v i.succ, g x := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add g hh,
      h₁,h₂,smul_eq_mul,mul_inv_cancel_left₀ hh]
  refine he.symm.trans (intervalIntegral.integral_congr ?_)
  intro t _
  change a*(sourcePdf _ * f _) = (a*sourcePdf _)*f _
  rw [mul_assoc]
  rfl

end Ellipse

end Wits.Gaussian.V14.Phase
