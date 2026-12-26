/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleCharged

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def Three (a b : Account) :=
  a.kept = b.kept ∧ a.second = b.second ∧ a.projected = b.projected

theorem account_iff {a b : Account} (hm : a.mass = b.mass) (he : a.effort = b.effort) :
    a = b ↔ Three a b := by
  cases a;cases b
  simp only [Account.mk.injEq,Three] at *
  exact ⟨fun h => ⟨h.2.1,h.2.2.2⟩,fun h => ⟨hm,h.1,he,h.2⟩⟩

def IColumns := Three (statement (doubled pieces)) referenceAccount
def DColumns := Three (statement cellsD) anchorAccount

theorem ref_check_three : ReferenceCheck ↔ IColumns :=
  account_iff computed_mass_ref computed_effort_ref

theorem anchor_check_three : AnchorCheck ↔ DColumns :=
  account_iff computed_mass_arc computed_effort_arc

theorem price_from_columns (h : IColumns) :
    0.16692231009554064768261826809 < benchmark ∧
    benchmark < 0.16692231009554064768261826810 :=
  decimal_I (ref_check_three.mpr h)

theorem difference_from_columns (h : IColumns) (d : DColumns) :
    4.32112011/10^23 < benchmark-centralOpt ∧ benchmark-centralOpt < 4.32112013/10^23 :=
  decimal_delta (ref_check_three.mpr h) (anchor_check_three.mpr d)

end Wits.Gaussian.Reference.Rule
