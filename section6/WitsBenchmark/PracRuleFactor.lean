/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleTiling_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem factor_118 : multiplier 118 / 24^59 < 3/10^50 := by
  norm_num [multiplier,Nat.factorial]

theorem scale_118 (ha : 0 ≤ a) (hb : a ≤ B) :
    multiplier (2*(58+1))*a/24^(58+1) ≤ B*(3/10^50) := by
  rw [mul_div_right_comm,mul_comm]
  exact mul_le_mul hb factor_118.le (by unfold multiplier;positivity) (ha.trans hb)

end Wits.Gaussian.Reference.Rule
