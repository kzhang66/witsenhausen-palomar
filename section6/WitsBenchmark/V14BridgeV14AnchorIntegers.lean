/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYPhysicalCost
public import WitsBenchmark.PracRuleAnchorPrice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Link
open Parameters Search Reference V13 V13.FixedPath V13.Flow
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

set_option maxHeartbeats 250000000
set_option maxRecDepth 50000
set_option Elab.async false

def literal (i : Fin 13) : Rule.IntegerCell :=
  (Rule.arcRows[i.val]?).getD (0,0,[])

theorem same_numbers : ∀ i : Fin 13,
    (literal i).1 = cutZ i.castSucc ∧ (literal i).2.1 = cutZ i.succ ∧
    (literal i).2.2 = List.ofFn (fun k : Fin 11 => FixedPath.central (coeffRow i k)) := by
  decide +kernel

theorem same_rows (i : Fin 13) :
    (Rule.atIndex i.val).1 = phaseCut pinned i.castSucc ∧
    (Rule.atIndex i.val).2.1 = phaseCut pinned i.succ ∧
    (Rule.atIndex i.val).2.2 = List.ofFn (fun k : Fin 11 => arcSeries (coeffRow i k) (phaseVar pinned)) := by
  change Rule.decimal (literal i).1 = _ ∧ Rule.decimal (literal i).2.1 = _ ∧
    (literal i).2.2.map Rule.decimal = _
  obtain ⟨hl,hr,hv⟩ := same_numbers i
  rw [hl,hr,hv,List.map_ofFn,switch_zero,switch_zero]
  refine ⟨rfl,rfl,congrArg _ ?_⟩
  funext k
  rw [Function.comp_apply,phaseVar,sub_self,zero_div,series_zero]
  rfl

end Wits.Gaussian.V14.Link
