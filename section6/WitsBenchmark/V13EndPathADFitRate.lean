/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADRelative

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem rateN_relative (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) (y : ℝ) :
    |rateN θ y i x| ≤ (45*phaseMult y+1.39)*rowMass θ y i x := by
  have hh : 0 ≤ phaseMult y := by unfold phaseMult;positivity
  have hp := (wide_pos ht y i x).le
  obtain ⟨_,_,_,hu,hd,_⟩ := phase_sizes ht hx i
  rw [rateN]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (wide_pos ht y i x)]
  linarith only [mul_le_mul (rateP_relative ht hx i y) hu (abs_nonneg _) (mul_nonneg hh hp),
    mul_le_mul_of_nonneg_left hd hp]

theorem fitted_key_rate (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    |fitPrime θ y| ≤ phaseFitCap y := by
  have hd : |denPrime θ y| ≤ phaseMult y*density0 θ y := by
    refine relative_phase_bound (g:=rateP θ y)
      (fun i => rateP_cont continuous_const continuous_const continuous_id i)
      fun i x hx => rateP_relative ht hx i y
  have hm : |momPrime θ y| ≤ (45*phaseMult y+1.39)*density0 θ y := by
    exact relative_phase_bound (g:=rateN θ y)
      (fun i => rateN_cont continuous_const continuous_const continuous_id i)
      fun i x hx => rateN_relative ht hx i y
  rw [fitPrime,abs_div,abs_of_pos (wide_den ht y),div_le_iff₀ (wide_den ht y)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,phaseFitCap]
  linarith only [hm,mul_le_mul hd (wide_fit ht y) (abs_nonneg _) ((abs_nonneg _).trans hd)]

theorem phase_posterior_derivative (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    |deriv (fun t => fitted0 t y) θ| ≤ 1.39+90*(4+1.39*(|y|+45)) := by
  rw [(fit_phase_deriv ht y).deriv]
  exact fitted_key_rate ht y

end Wits.Gaussian.V13.FixedPath
