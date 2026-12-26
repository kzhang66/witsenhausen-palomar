/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracRuleMachin

@[expose] public section

/-! ### PracRuleAt5 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

set_option maxRecDepth 16000
set_option maxHeartbeats 34000000
theorem atan5 :
    197395559849880758370049765194790293447585103787852101517688940241033969978243/10^78 ≤ Real.arctan (1/5) ∧
    Real.arctan (1/5) ≤ 197395559849880758370049765194790293447585103787852101517688940241033969978244/10^78 := by
  constructor
  · apply le_trans _ (angle_low (by norm_num : (0:ℝ) ≤ 1/5))
    norm_num [angle]
  apply (angle_high (by norm_num : (0:ℝ) ≤ 1/5)).trans
  norm_num [angle]

end Wits.Gaussian.Reference.Rule
end
end

/-! ### PracRuleAt239 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

set_option maxRecDepth 16000
set_option maxHeartbeats 34000000
theorem atan239 :
    4184076002074723864538214959285452741048065307631950827019612887181778341422/10^78 ≤ Real.arctan (1/239) ∧
    Real.arctan (1/239) ≤ 4184076002074723864538214959285452741048065307631950827019612887181778341423/10^78 := by
  constructor
  · apply le_trans _ (angle_low (by norm_num : (0:ℝ) ≤ 1/239))
    norm_num [angle]
  apply (angle_high (by norm_num : (0:ℝ) ≤ 1/239)).trans
  norm_num [angle]

end Wits.Gaussian.Reference.Rule
end
end
