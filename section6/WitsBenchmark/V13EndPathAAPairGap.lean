/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAAPosterior
public import WitsBenchmark.V13EndPathWRowControl

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

def rowAtom (q : Bool) (e t : ℝ) :=
  if q then e*(1+e*t/2) else e^2

theorem tightened_fit (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 60) :
    |val430 (fit430 θ k)-gridFit θ (grid135 k)| ≤ 2/10^31+eps430 := by
  have hp := (computed_positive ht hk).1
  rw [scaled_fit θ k (lt_trans (by norm_num) hp)]
  exact (abs_sub_le _ (approxMean θ k/approxMass θ k) _).trans
    ((add_le_add (phase_width _) (mean430_error ht hk)).trans (le_of_eq (add_comm _ _)))

theorem rowAtom_bound (q : Bool) (ha : |a| ≤ 90) (ht : |t| ≤ 105) :
    |rowAtom q a t| ≤ 500000 := by
  cases q
  · rw [rowAtom,if_neg (by decide),abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans (by norm_num)
  rw [rowAtom,if_pos rfl,abs_mul]
  have h : |1+a*t/2| ≤ 4726 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [mul_le_mul ha ht (abs_nonneg _) (by norm_num)]
  exact (mul_le_mul ha h (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem rowAtom_gap (q : Bool) (ha : |a| ≤ 90) (ht : |t| ≤ 105)
    (he : |b-a| ≤ 2/10^31+2*eps430) (hz : |z-t| ≤ eps430) :
    |rowAtom q b z-rowAtom q a t| ≤ 3/10^27 := by
  have hh : |b| ≤ 91 := by
    linarith only [abs_sub_abs_le_abs_sub b a,ha,he,eps430_tiny]
  have hw : |b+a| ≤ 181 := (abs_add_le _ _).trans (by linarith only [hh,ha])
  have hd : |b^2-a^2| ≤ (2/10^31+2*eps430)*181 := by
    rw [show b^2-a^2 = (b-a)*(b+a) by ring,abs_mul]
    exact mul_le_mul he hw (abs_nonneg _) (by linarith only [eps430_pos])
  cases q
  · simp only [rowAtom,Bool.false_eq_true,if_false]
    linarith only [hd,eps430_tiny]
  rw [rowAtom,rowAtom,if_pos rfl,if_pos rfl,
    show b*(1+b*z/2)-a*(1+a*t/2) =
      (b-a)+((b^2-a^2)*t+b^2*(z-t))/2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h1 := mul_le_mul hd ht (abs_nonneg _) (by linarith only [eps430_pos])
  have h2 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hh 2) hz (abs_nonneg _) (by norm_num)
  have h3 := abs_add_le ((b^2-a^2)*t) (b^2*(z-t))
  rw [abs_mul,abs_mul,abs_pow] at h3
  linarith only [h3,h1,h2,eps430_tiny,he]

end Wits.Gaussian.V13.FixedPath
