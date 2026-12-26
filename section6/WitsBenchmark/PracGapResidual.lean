/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracVertexCash
public import WitsBenchmark.PracEdgeCase

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
variable {i j l r : ℤ}

def middle (i j l r : ℤ) := Finset.Ioo (i+l) (j-r)
def baseline (S : Finset ℤ) (u : ℕ) := Route.pay (zMass S pointMass) u
def costH (i j l r : ℤ) := baseline (middle i j l r) 45000000

theorem flat_payment (S : Finset ℤ) (u : ℕ) :
    feeMass (baseline S u) ≤ budget S cash (fun _ => feeCost u) := by
  refine (Route.pay_bound (zMass S pointMass) u).trans (le_of_eq ?_)
  rw [zMass,Nat.cast_sum,Finset.sum_div,Finset.sum_mul];rfl

theorem short_total (e : GEdge h a z i j l r) (hl : j-i < 200) :
    feeMass (costH i j l r) ≤ budget (middle i j l r) cash (fun k => betweenCost h a z (site k)) := by
  refine (flat_payment _ _).trans (budget_le (fun k _ => cash_pos k) ?_)
  intro k hk
  obtain ⟨h1,h2⟩ := Finset.mem_Ioo.mp hk
  rw [(e.missing hl h1 h2).1]
  norm_num [feeCost]

theorem no_false_drop (e : GEdge h a z i j l r) (hl : j-i < 200) :
    88 ≤ j-i ∧ l+r ≤ j-i-1 ∧
    (if l+r=j-i-1 then |l-r| ≤ 31 else 65 ≤ min l r) := by
  have hh := e.short_cases hl
  refine ⟨le_trans (by decide : (88:ℤ) ≤ 115) e.large,hh.1,?_⟩
  rcases hh.2 with h|h
  · rw [if_pos h.1];exact h.2
  rw [if_neg h.1.ne]
  exact le_min h.2.1 h.2.2.1

theorem delta_site (a z t : ℝ) :
    site (index z t-index a t) = move z t-move a t := by
  rw [← index_move,← index_move,site,site,site,Int.cast_sub,mul_sub]

theorem index_nat (E : Facing) (t : ℝ) :
    ((E.index t):ℤ) = index (E.z+E.g) t-index E.z t := by
  have he : site (index (E.z+E.g) t-index E.z t) = site (E.index t) := by
    rw [delta_site,← show E.dist t = move (E.z+E.g) t-move E.z t by rfl,(E.correct t).1]
    rw [gap,site,Int.cast_natCast];ring
  exact le_antisymm (grid_order.mp he.ge) (grid_order.mp he.le)

end Wits.Gaussian.Local.Table
