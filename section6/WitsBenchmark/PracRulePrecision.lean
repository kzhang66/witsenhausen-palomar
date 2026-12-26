/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleThree
public import WitsBenchmark.PracRuleAnchorPrice
public import Wits.Benchmark

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem stored_intervals :
    166922310095540647682618268095939/10^33 < referenceAccount.total-1/10^32 ∧
    referenceAccount.total+1/10^32 < 166922310095540647682618268095960/10^33 ∧
    166922310095540647682575056894767/10^33 < anchorAccount.total-1/10^32 ∧
    anchorAccount.total+1/10^32 < 166922310095540647682575056894788/10^33 := by
  norm_num [Account.total,referenceAccount,anchorAccount,S]

theorem full_scaled (hc : ReferenceCheck) :
    166922310095540647682618268095939 < benchmark*10^33 ∧
    benchmark*10^33 < 166922310095540647682618268095960 := by
  obtain ⟨hu,hv⟩ := abs_lt.mp (reference_link hc)
  constructor <;> linarith only [hu,hv,stored_intervals.1,stored_intervals.2.1]

theorem core_scaled (hc : AnchorCheck) :
    166922310095540647682575056894767 < centralOpt*10^33 ∧
    centralOpt*10^33 < 166922310095540647682575056894788 := by
  obtain ⟨hu,hv⟩ := abs_lt.mp (anchor_link hc)
  constructor <;> linarith only [hu,hv,stored_intervals.2.2.1,stored_intervals.2.2.2]

theorem delta_scaled (hr : ReferenceCheck) (ha : AnchorCheck) :
    43211201151 < (benchmark-centralOpt)*10^33 ∧ (benchmark-centralOpt)*10^33 < 43211201192 := by
  have h0 : 43211201151/10^33 < referenceAccount.total-anchorAccount.total-2/10^32 ∧
      referenceAccount.total-anchorAccount.total+2/10^32 < 43211201192/10^33 := by
    norm_num [Account.total,referenceAccount,anchorAccount,S]
  obtain ⟨h1,h2⟩ := abs_lt.mp (reference_link hr)
  obtain ⟨h3,h4⟩ := abs_lt.mp (anchor_link ha)
  constructor <;> linarith only [h1,h2,h3,h4,h0.1,h0.2]

end Wits.Gaussian.Reference.Rule
