/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACIntegrate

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

theorem phasePair.blend {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, |x| ≤ 1 → phasePair (f x) (g x)) (d : Bool) :
    phasePair (phaseBlend d f) (phaseBlend d g) := by
  cases d
  · exact phasePair.integrate hf hg h
  exact phasePair.sum (g:=fun j => (ruleCoeff j:ℂ)*f (ruleNode j))
    (f:=fun j => (ruleCoeff j:ℂ)*g (ruleNode j)) fun j =>
      (h _ (nodes_checked j).2.le).scale (lt_trans (by norm_num) (nodes_checked j).1)

theorem phase_mass_lower {f : ℝ → ℂ} (hf : Continuous f)
    (h : ∀ x, |x| ≤ 1 → coherent (f x)) (d : Bool) :
    0.8205*phaseMass d (fun x => ‖f x‖) ≤ (phaseBlend d f).re := by
  cases d <;> simp only [phaseMass,phaseBlend,Bool.false_eq_true,if_false,if_true]
  · rw [phase_re hf,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num)
      ((continuous_const.mul hf.norm).intervalIntegrable _ _)
      ((Complex.continuous_re.comp hf).intervalIntegrable _ _)
      fun x hx => h x (abs_le.mpr hx)
  rw [Complex.re_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Complex.re_ofReal_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h _ (nodes_checked j).2.le)
    (le_trans (by norm_num) (nodes_checked j).1.le)

end Wits.Gaussian.V13.FixedPath
