/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleTruncate
public import WitsBenchmark.PracRuleComplex

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def error (B : ℝ) := B * (2/10^76 + 6 * (2/7)^96)

theorem partial_rule {a : ℕ → ℝ} (hb : 0 ≤ B) (h : ∀ i, |a i| ≤ decay B i) :
    |quadrature (pieceSum a) - (∫ x in (-1:ℝ)..1, pieceSum a x)| ≤ 2*B * (1/10^76) := by
  have ht : ∀ i ∈ Finset.range 96, IntervalIntegrable (fun t : ℝ => a i*t^i) volume (-1) 1 :=
    fun _ _ => (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
  unfold quadrature pieceSum
  rw [rule_sum,intervalIntegral.integral_finsetSum ht,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (coefficient_sum hb h) (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [intervalIntegral.integral_const_mul,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (moment_close (Finset.mem_range.mp hi)).le (abs_nonneg _)

theorem analytic_rule {a : ℕ → ℝ} (hb : 0 ≤ B) (h : ∀ i, |a i| ≤ decay B i)
    (hc : IntervalIntegrable f volume (-1) 1)
    (hf : ∀ x : ℝ, |x| ≤ 1 → HasSum (fun i => a i*x^i) (f x)) :
    |quadrature f - (∫ x in (-1:ℝ)..1, f x)| ≤ error B := by
  let E := 1.4*decay B 96
  have hp : 0 ≤ E := by unfold E decay;positivity
  have hr : ∀ x : ℝ, |x| ≤ 1 → |f x-pieceSum a x| ≤ E :=
    fun x hx => series_tail h hx (hf _ hx)
  have h1 := rule_size hp hr
  have h2 := integral_size hr
  rw [quadrature,rule_sub,← quadrature] at h1
  rw [intervalIntegral.integral_sub hc ((sum_continuous _).intervalIntegrable _ _)] at h2
  have h3 := partial_rule hb h
  have hh : 2.01*E+2*E+2*B * (1/10^76) ≤ error B := by
    unfold E error decay
    norm_num
    linarith
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,hh]

def realSlice (F : ℂ → ℂ) (x : ℝ) := (F x).re

theorem disk_rule {F : ℂ → ℂ} (hb : 0 ≤ B) (hd : Differentiable ℂ F)
    (h : ∀ z : ℂ, ‖z‖ ≤ 3.5 → ‖F z‖ ≤ B) :
    |quadrature (realSlice F) - (∫ t in (-1:ℝ)..1, realSlice F t)| ≤ error B := by
  have hc : Continuous (realSlice F) :=
    Complex.continuous_re.comp (hd.continuous.comp Complex.continuous_ofReal)
  exact analytic_rule hb (cauchy_major h) (hc.intervalIntegrable _ _)
    (fun _ hx => real_series hd.differentiableOn hx)

theorem all_cell_error : 18*error (4*10^9) < 3/10^41 := by
  norm_num [error]

end Wits.Gaussian.Reference.Rule
