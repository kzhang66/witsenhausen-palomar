/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Main83Density

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77.Width
open Parameters Reference
set_option maxHeartbeats 3500000
set_option autoImplicit false
set_option Elab.async false
variable {a b : ℝ}

theorem q_reflected (a b : ℝ) (f : ℝ → ℝ) :
    Q (-b) (-a) f = Q a b (fun t => f (-t)) := by
  unfold Q
  rw [← intervalIntegral.integral_comp_neg (a:=a) (b:=b)]
  simp_rw [show ∀ t, ρ (-t) = ρ t by intro t;rw [rho_eq,rho_eq,neg_sq]]

theorem mean_reflected (hab : a < b) :
    arcMean classical id (-b) (-a) = -arcMean classical id a b := by
  unfold arcMean
  rw [normalized (neg_lt_neg hab),normalized hab,q_reflected,q_reflected,
      show (fun t : ℝ => id (-t)) = (fun t => (-1:ℝ)*id t) by funext t;simp,
      qmul,neg_one_mul,neg_div]




end Wits.Gaussian.V14.Staircase.Central77.Width
