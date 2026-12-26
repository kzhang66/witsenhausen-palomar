/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACPair

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

def phaseMass (d : Bool) (f : ℝ → ℝ) :=
  if d then ∑ j, ruleCoeff j*f (ruleNode j) else ∫ x in (-1:ℝ)..1, f x

def phaseBlend (d : Bool) (f : ℝ → ℂ) :=
  if d then ∑ j, (ruleCoeff j:ℂ)*f (ruleNode j) else ∫ x in (-1:ℝ)..1, f x

theorem phase_re {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ x in (-1:ℝ)..1, f x).re = ∫ x in (-1:ℝ)..1, (f x).re :=
  (Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)).symm

theorem phasePair.integrate {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, |x| ≤ 1 → phasePair (f x) (g x)) :
    phasePair (∫ x in (-1:ℝ)..1, f x) (∫ x in (-1:ℝ)..1, g x) := by
  have hr : Continuous (fun x => (f x).re) := Complex.continuous_re.comp hf
  have hab : (-1:ℝ) < 1 := by norm_num
  refine ⟨?_,?_,?_⟩
  · rw [phase_re hf]
    exact intervalIntegral.integral_pos hab hr.continuousOn
      (fun x hx => (h x (abs_le.mpr ⟨hx.1.le,hx.2⟩)).pos.le)
      ⟨0,by norm_num,(h 0 (by norm_num)).pos⟩
  · rw [coherent,phase_re hf]
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hab.le)
      (by norm_num : (0:ℝ) ≤ 0.8205)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab.le
      ((continuous_const.mul hf.norm).intervalIntegrable _ _) (hr.intervalIntegrable _ _)
      fun x hx => (h x (abs_le.mpr hx)).cone
  rw [phase_re hf,← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.norm_integral_le_integral_norm hab.le).trans
    (intervalIntegral.integral_mono_on hab.le (hg.norm.intervalIntegrable _ _)
      ((continuous_const.mul hr).intervalIntegrable _ _) fun x hx => (h x (abs_le.mpr hx)).mean)

end Wits.Gaussian.V13.FixedPath
