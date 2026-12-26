/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseApprox

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Ellipse

variable {F P : ℂ → ℂ} {B : ℝ} {a : ℕ → ℂ} {N k : ℕ}

def coef (F : ℂ → ℂ) (k : ℕ) :=
  (∫ t in (0:ℝ)..2*Real.pi, F (jouk (circle6 t))*mode (-k) t) /
    ((alpha k:ℂ) * ((2*Real.pi:ℝ):ℂ))

theorem alpha_lower (k : ℕ) : (6:ℝ)^k/2 ≤ alpha k := by
  rw [alpha]
  split
  next h => rw [h];norm_num
  exact le_rfl

theorem alpha_pos (k : ℕ) : 0 < alpha k := lt_of_lt_of_le (by positivity) (alpha_lower k)

theorem coef_poly (hp : ∀ z, P z = ∑ j ∈ Finset.range N, a j*T j z)
    (hk : k < N) : coef P k = a k := by
  have ha : (alpha k:ℂ) ≠ 0 := by exact_mod_cast (alpha_pos k).ne'
  have ht : ((2*Real.pi:ℝ):ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [coef,coeff_integral hp hk,div_eq_iff (mul_ne_zero ha ht),mul_assoc]

/-- The bound is uniform in the degree, including the constant term. -/
theorem coef_bound (hb : ∀ t, ‖F (jouk (circle6 t))‖ ≤ B) (k : ℕ) :
    ‖coef F k‖ ≤ 2*B*((6:ℝ)⁻¹)^k := by
  have hh : ‖∫ t in (0:ℝ)..2*Real.pi, F (jouk (circle6 t))*mode (-k) t‖ ≤
      B*|(2*Real.pi:ℝ)-0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro t _
    rw [norm_mul,mode_norm,mul_one]
    exact hb t
  rw [sub_zero,abs_of_pos Real.two_pi_pos] at hh
  have hB := (norm_nonneg _).trans (hb 0)
  rw [coef,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos Real.two_pi_pos,abs_of_pos (alpha_pos k),
    div_le_iff₀ (mul_pos (alpha_pos k) Real.two_pi_pos),←mul_assoc]
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ Real.two_pi_pos.le)
  rw [inv_pow,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (6:ℝ)^k)]
  linarith only [mul_le_mul_of_nonneg_left (alpha_lower k) hB]

theorem circle_cont : Continuous (fun t => jouk (circle6 t)) := by
  have hc : Continuous circle6 := continuous_const.mul (mode_cont 1)
  exact (hc.add (hc.inv₀ circle_pos)).div_const _

theorem coef_close (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    (hp : ∀ z, P z = ∑ j ∈ Finset.range N, a j*T j z)
    (he : ∀ z, ‖z‖ ≤ 3.1 → ‖F z-P z‖ < B)
    (hk : k < N) : ‖coef F k - a k‖ ≤ 2*B*((6:ℝ)⁻¹)^k := by
  have hc : Continuous (fun t => F (jouk (circle6 t))) :=
    hf.continuousOn.comp_continuous circle_cont (by
      intro t
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (circle_radius t).trans (by norm_num))
  have hd : Continuous (fun t => P (jouk (circle6 t))*mode (-k) t) := by
    simp only [hp,Finset.sum_mul]
    exact continuous_finsetSum _ fun i _ => response_cont (a i) i k
  have h : coef F k - coef P k = coef (fun z => F z-P z) k := by
    simp only [coef,sub_mul,intervalIntegral.integral_sub
      ((hc.fun_mul (mode_cont _)).intervalIntegrable _ _) (hd.intervalIntegrable _ _),sub_div]
  rw [coef_poly hp hk] at h
  rw [h]
  exact coef_bound (F:=fun z => F z-P z) (fun t => (he _ (circle_radius t)).le) k

end Ellipse

end Wits.Gaussian.V14.Phase
