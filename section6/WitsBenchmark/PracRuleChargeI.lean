/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleCollect

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Raw

def totalI (f : Atom → ℤ) (cs : List (List Atom)) := (cs.map (fun a => (a.map f).sum)).sum

def srcCharge (p : Atom) := p.2.2 * (p.2.1-p.1)^2
def srcMass (p : Atom) := p.2.2

theorem index_integer {α : Type} (l : List α) (f : α → ℤ) :
    (l.map f).sum = ∑ i, f (l.get i) := by
  have he := List.sum_ofFn (f:=f ∘ l.get)
  rw [← List.map_ofFn,List.ofFn_get] at he
  exact he

theorem total_get (cs : List Piece) (f : Atom → ℤ) :
    totalI f (tuples cs) =
      ∑ i : Slot cs, f (sourceI cs i,signalI cs i,massI cs i) := by
  simp only [totalI,tuples,List.map_map,Function.comp_def]
  rw [index_integer,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  exact index_integer nodes (fun d => f (atomR (cs.get i) d))

theorem source_totals (cs : List Piece) :
    (statement cs).mass = totalI srcMass (tuples cs) ∧
    (statement cs).effort = totalI srcCharge (tuples cs) := by
  simp only [statement,accumulate,account,total_get,srcMass,srcCharge,effortI,and_self]

end Wits.Gaussian.Reference.Rule
