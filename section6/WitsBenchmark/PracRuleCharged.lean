/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleRowsRef
public import WitsBenchmark.PracRuleRowsArc
public import WitsBenchmark.PracRuleChargeI

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Raw
set_option maxRecDepth 45000
set_option maxHeartbeats 30000000

theorem computed_mass_ref :
    (statement (doubled pieces)).mass = referenceAccount.mass := by
  rw [(source_totals _).1,atoms_Ref]
  decide +kernel

theorem computed_mass_arc :
    (statement cellsD).mass = anchorAccount.mass := by
  rw [(source_totals _).1,atoms_Arc]
  decide +kernel

theorem computed_effort_ref :
    (statement (doubled pieces)).effort = referenceAccount.effort := by
  rw [(source_totals _).2,atoms_Ref]
  decide +kernel

theorem computed_effort_arc :
    (statement cellsD).effort = anchorAccount.effort := by
  rw [(source_totals _).2,atoms_Arc]
  decide +kernel

theorem source_mass_true :
    (∑ i, decode (massI (doubled pieces)) i) < 1.001 ∧
    (∑ i, decode (massI cellsD) i) < 1.001 := by
  have he (cs : List Piece) : (∑ i, decode (massI cs) i) = cents (statement cs).mass := by
    simp only [statement,accumulate,account,decode,cents,Int.cast_sum,Finset.sum_div]
  rw [he,he,computed_mass_ref,computed_mass_arc]
  norm_num [referenceAccount,anchorAccount,cents,S]

end Wits.Gaussian.Reference.Rule
