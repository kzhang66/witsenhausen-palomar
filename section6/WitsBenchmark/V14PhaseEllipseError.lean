/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseRule
public import WitsBenchmark.V14PhaseEllipseTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Ellipse

variable {x w : Fin 48 → ℝ} {F : ℂ → ℂ} {B : ℝ}

def realPolynomial (F : ℂ → ℂ) (N : ℕ) (z : ℝ) :=
  ∑ k ∈ Finset.range N, (coef F k).re * cheb k z

theorem poly_re (F : ℂ → ℂ) (N : ℕ) (z : ℝ) :
    (approx F N z).re = realPolynomial F N z := by
  simp only [approx,realPolynomial,Complex.re_sum,realT,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]

theorem polynomial_error (h : Rule x w) (hb : ∀ t, ‖F (jouk (circle6 t))‖ ≤ B)
    (hB : 0 < B) : |discrepancy x w (realPolynomial F 96)| ≤ 4*B/10^76 := by
  have he : discrepancy x w (realPolynomial F 96) =
      ∑ k ∈ Finset.range 96, (coef F k).re * discrepancy x w (cheb k) :=
    linear_comb _ _ cheb_cont
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hg : 0 < growth := lt_of_lt_of_le zero_lt_one growth_bounds.1
  have hr : growth*(6:ℝ)⁻¹ < 1 := by linarith only [growth_bounds.2]
  have hs : ∑ k ∈ Finset.range 96, (growth*(6:ℝ)⁻¹)^k ≤ 2 := by
    refine (geometric_sum (by positivity) hr 96).trans ?_
    rw [←one_div,div_le_iff₀ (by linarith only [hr] : 0 < 1-growth*(6:ℝ)⁻¹)]
    linarith only [growth_bounds.2]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2*B/10^76 by positivity)).trans (by linarith))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [abs_mul]
  refine (mul_le_mul ((Complex.abs_re_le_norm _).trans (coef_bound hb k))
    (basis_error h (Finset.mem_range.mp hk)) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

theorem rule_error (h : Rule x w)
    (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    (hb : ∀ t, ‖F (jouk (circle6 t))‖ ≤ B) (hB : 0 < B) :
    |discrepancy x w (fun z => (F z).re)| < B/10^73 := by
  let f := fun z : ℝ => (F z).re
  let p := realPolynomial F 96
  have hi : IntervalIntegrable f volume (-1:ℝ) 1 := by
    have hc := hf.continuousOn.comp (Complex.continuous_ofReal.continuousOn
      (s:=uIcc (-1:ℝ) 1)) (by
        intro y hy
        rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
        rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hy
        exact (abs_le.mpr hy).trans (by norm_num))
    exact (Complex.continuous_re.comp_continuousOn hc).intervalIntegrable
  have hp : IntervalIntegrable p volume (-1:ℝ) 1 := by
    have hc : Continuous p := continuous_finsetSum _ fun k _ =>
      continuous_const.mul (cheb_cont k)
    exact hc.intervalIntegrable _ _
  have he (z : ℝ) (hz : |z| ≤ 1) : |f z - p z| ≤ 9*B*((6:ℝ)⁻¹)^96 := by
    unfold f p
    rw [←poly_re,←Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (ellipse_tail hf hb hB hz _)
  have hr := discrepancy_abs (f:=fun z => f z-p z) h he
  rw [discrepancy_sub hi hp] at hr
  have hm : |discrepancy x w p| ≤ 4*B/10^76 := polynomial_error h hb hB
  change |discrepancy x w f| < B/10^73
  have ht : |discrepancy x w f| ≤ |discrepancy x w f-discrepancy x w p| +
      |discrepancy x w p| := by
    simpa only [sub_add_cancel] using
      abs_add_le (discrepancy x w f-discrepancy x w p) (discrepancy x w p)
  linarith only [ht,hr,hm,hB]

end Ellipse

end Wits.Gaussian.V14.Phase
