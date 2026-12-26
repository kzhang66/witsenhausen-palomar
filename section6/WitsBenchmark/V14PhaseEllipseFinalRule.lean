/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseMixed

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

def mixedIntegral (θ : ℝ) (v w : Fin 14 → ℝ) (i : Fin 13) (g : ℝ → ℝ) :=
  ∫ x in displaced θ v i.castSucc..displaced θ v i.succ, g (raised θ w i x)*sourcePdf x

def mixedMesh (θ : ℝ) (v w : Fin 14 → ℝ) (i : Fin 13) (g : ℝ → ℝ) :=
  ∑ j, ruleCoeff j*sourceW (displaced θ v) i (ruleNode j)*
    g (raised θ w i (pointW (displaced θ v) i (ruleNode j)))

theorem mixed_change (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (w : Fin 14 → ℝ) (i : Fin 13) (g : ℝ → ℝ) :
    mixedIntegral θ v w i g = referenceW (fun t =>
      sourceW (displaced θ v) i t*g (raised θ w i (pointW (displaced θ v) i t))) := by
  let f := fun x => g (x-lifted v i+lifted w i)
  have hh (x) : f (raised θ v i x) = g (raised θ w i x) := by
    simp only [f,raised,add_sub_cancel_right]
  refine Eq.trans ?_ ((moved_change ht hv i f).trans ?_)
  · refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hh,mul_comm]
  simp only [hh]

structure AnalyticColumn (g : ℝ → ℝ) : Prop where
  extension : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ x : ℝ, G x = (g x:ℂ)) ∧
    ∀ z : ℂ, ‖z‖ ≤ 47 → |z.im| ≤ 1.81 → ‖G z‖ ≤ 10^20

theorem AnalyticColumn.continuous {g : ℝ → ℝ} (hg : AnalyticColumn g) : Continuous g := by
  obtain ⟨G,hG,hr,_⟩ := hg.extension
  have hh : Continuous (fun x : ℝ => (G x).re) :=
    Complex.continuous_re.comp (hG.continuous.comp Complex.continuous_ofReal)
  simpa only [hr,Complex.ofReal_re] using hh

theorem product_source_rule (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hw : ∀ j, |w j| ≤ 0.002) (i : Fin 13) {f g : ℝ → ℝ}
    (hf : AnalyticColumn f) (hg : AnalyticColumn g) :
    |mixedMesh θ v w i (fun x => f x*g x) - mixedIntegral θ v w i (fun x => f x*g x)| <
    1/10^29 := by
  obtain ⟨F,hF,hf',hBF⟩ := hf.extension
  obtain ⟨G,hG,hg',hBG⟩ := hg.extension
  let U := mixedSignal θ v w i
  let P : ℂ → ℂ := fun z => complexSource (displaced θ v) i z*(F (U z)*G (U z))
  have hU : Differentiable ℂ U := mixed_diff _ _ _ _
  have hP : Differentiable ℂ P := by
    refine Differentiable.mul ?_ ((hF.comp hU).mul (hG.comp hU))
    unfold complexSource complexNode
    fun_prop
  have hb (t) : ‖P (jouk (circle6 t))‖ ≤ 10^44 := by
    obtain ⟨_,h₁,h₂⟩ := mixed_limit ht hv hw i t
    unfold P U
    rw [norm_mul,norm_mul]
    exact (mul_le_mul (source_cap ht hv i t).le
      (mul_le_mul (hBF _ h₁ h₂) (hBG _ h₁ h₂) (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)).trans (by norm_num)
  have hh := moved_quadrature hP.differentiableOn hb (by positivity)
  have he (t : ℝ) : (P t).re =
      sourceW (displaced θ v) i t*(f (raised θ w i (pointW (displaced θ v) i t))*
      g (raised θ w i (pointW (displaced θ v) i t))) := by
    unfold P U
    rw [real_source,mixed_real,hf',hg',←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.ofReal_re]
  simp_rw [he] at hh
  rw [mixed_change ht hv]
  simpa only [mixedMesh,discreteW,mul_assoc,show (10:ℝ)^44/10^73=1/10^29 by norm_num] using hh

end Ellipse

end Wits.Gaussian.V14.Phase
