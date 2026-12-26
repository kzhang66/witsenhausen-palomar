/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14TrialSeries
public import WitsBenchmark.PracRuleConstant

@[expose] public section

noncomputable section
namespace Wits.Gaussian.Trial
set_option maxHeartbeats 1200000

def scriptLow : ℕ := 3989422804014326779399460599343818684758
def scriptHigh : ℕ := 3989422804014326779399460599343818684759

theorem machin_normalizer :
    (scriptLow:ℝ) < (prec:ℝ) * unitFactor ∧ (prec:ℝ) * unitFactor < (scriptHigh:ℝ) := by
  obtain ⟨ha,hb⟩ := Reference.Rule.normal_226
  norm_num only [Reference.Rule.S,Reference.Rule.C] at ha hb
  norm_num only [prec,scriptLow,scriptHigh]
  constructor <;> linarith only [ha,hb]

theorem script_enclosed :
    lowC ≤ scriptLow ∧ scriptHigh = scriptLow + 1 ∧ scriptHigh ≤ highC := by decide +kernel

theorem machin_enclosure :
    (lowC:ℝ) ≤ (prec:ℝ)*unitFactor ∧ (prec:ℝ)*unitFactor ≤ highC :=
  ⟨le_trans (Nat.cast_le.mpr script_enclosed.1) machin_normalizer.1.le,
    le_trans machin_normalizer.2.le (Nat.cast_le.mpr script_enclosed.2.2)⟩

end Wits.Gaussian.Trial
