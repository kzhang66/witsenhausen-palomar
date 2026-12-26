/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWHolomorphic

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

theorem local_cap (force : Bool) (hh : |h y| ≤ 45) (hz : ‖z‖ ≤ R) :
    ‖integrandC force h z y‖ ≤ circleCap R y ∧
    ‖primeIntegrand force h z y‖ ≤ circleCap R y := by
  have hr := (norm_nonneg z).trans hz
  have hh' : ‖(h y:ℂ)‖ ≤ 45 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  have he := (norm_sub_le _ _).trans (add_le_add hz hh')
  have ht : ‖(y:ℂ)-z‖ ≤ |y|+R := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (le_refl _) hz
  have ha : ‖integrandFactor force (z-h y) (y-z)‖ ≤ algCap (R+45) (|y|+R) :=
    factor_estimate force he ht
  have hb := bound_prime force he ht
  have hd : 0 ≤ algCap (R+45) (|y|+R) := (norm_nonneg _).trans ha
  have hm := mul_le_mul ha ht (norm_nonneg _) hd
  have hp : ‖complexPhi (y-z)‖ ≤ tail R y*Real.exp (R^2/2) := by
    rw [exact_envelope,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
      zero_sub,neg_sq]
    have hw := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm z).trans hz) 2
    rw [sq_abs] at hw
    have hs := tail_le ((Complex.abs_re_le_norm z).trans hz) y
    exact mul_le_mul hs (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le ((bell_positive _).le.trans hs)
  have hu : 0 ≤ totalCap (R+45) (|y|+R) := by unfold totalCap;positivity
  rw [integrandC,primeIntegrand,norm_mul,norm_mul,circleCap,←mul_assoc,mul_comm (tail R y*_)]
  constructor
  · refine mul_le_mul (ha.trans ?_) hp (norm_nonneg _) hu
    unfold totalCap
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · apply mul_le_mul _ hp (norm_nonneg _) hu
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    unfold totalCap
    linarith

end Wits.Gaussian.V13.FixedPath
