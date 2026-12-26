/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleFactor
public import WitsBenchmark.PracRuleInfinite

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {F : ℂ → ℂ} {A : ℤ → ℝ}

theorem infinite_quadrature (h : StripCap F A) (hu : ∑' j, A j ≤ B) :
    |meshSum F - ∫ x, realAxis F x| ≤ B*(3/10^50) := by
  have hh (j : ℤ) : 0 ≤ A j :=
    (norm_nonneg _).trans (h.bound j 0 (by norm_num) _
      (Metric.mem_closedBall_self (by norm_num)))
  exact (mesh_error h 58).trans (scale_118 (tsum_nonneg hh) hu)

theorem mesh_mass (h : StripCap F A) (hu : ∑' j, A j ≤ 10^9) :
    |meshSum F - ∫ x, realAxis F x| < 1/10^40 :=
  (infinite_quadrature h hu).trans_lt (by norm_num)

theorem mesh_price (h : StripCap F A) (hu : ∑' j, A j ≤ 10^12) :
    |meshSum F - ∫ x, realAxis F x| < 1/10^37 :=
  (infinite_quadrature h hu).trans_lt (by norm_num)

end Wits.Gaussian.Reference.Rule
