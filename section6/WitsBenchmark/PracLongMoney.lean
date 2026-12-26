/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBothMixed
public import WitsBenchmark.PracLongEdge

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
variable {S : Finset ℤ} {i j : ℤ} {F : ℤ → ℝ} {p : ℕ}

def reserve (i j : ℤ) := 520-4*((j-i).natAbs+1)
def extraUnit (i j : ℤ) := min 10000000 (400*reserve i j*reserve i j)
def extraCost (i j : ℤ) := Route.pay (pointMass j) (extraUnit i j)
def endFee (i : ℤ) (S : Finset ℤ) (p : ℕ) :=
  Route.ending (∑ j ∈ S, extraCost i j) p

theorem extra_formula (hj : |j-i| ≤ 99) :
    feeCost (extraUnit i j) = supplement i j := by
  have hl : 4*((j-i).natAbs+1) ≤ 520 := by have := abs_le.mp hj;omega
  rw [extraUnit,cost_min,supplement,extra]
  congr 1
  · norm_num [feeCost]
  rw [feeCost,reserve,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hl]
  push_cast
  rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
  ring

theorem extra_money (hj : |j-i| ≤ 99) :
    feeMass (extraCost i j) ≤ cash j * supplement i j := by
  rw [← extra_formula hj]
  exact Route.pay_bound _ _

theorem extra_total (hS : ∀ j ∈ S, |j-i| ≤ 99) :
    feeMass (∑ j ∈ S, extraCost i j) ≤ budget S cash (supplement i) := by
  rw [cash_sum]
  exact Finset.sum_le_sum fun _ hj => extra_money (hS _ hj)

theorem end_cap (p : ℕ) (hS : ∀ j ∈ S, |j-i| ≤ 99) :
    feeMass (endFee i S p) ≤ min (0.0145*feeMass p) (budget S cash (supplement i)) := by
  rw [endFee,Route.ending,min_mass]
  refine min_le_min ?_ (extra_total hS)
  refine (Route.pay_bound _ _).trans ?_
  rw [feeMass]
  exact le_of_eq (by push_cast;ring)

theorem ending_budget (hG : R h a < 0.16) (hi : |site i-a| < 0.04)
    (hf : ∀ j ∈ S, Sites.Facing h a (site j) w) (hS : ∀ j ∈ S, |j-i| ≤ 99)
    (hh : ∀ j ∈ S, restraint h a (site j) ≤ F j)
    (hp : feeMass p ≤ y) (hw : 0 ≤ w) :
    budget S cash (fun _ => 0.35) + feeMass (endFee i S p) ≤ budget S cash F+y*w :=
  (add_le_add le_rfl (end_cap p hS)).trans (price99 hG hi hf (fun j _ => cash_pos j)
    hS hh (by unfold feeMass;positivity) hp hw)

theorem pay_from_H (p : ℕ) (hS : ∀ j ∈ S, |j-i| ≤ 99) :
    budget S cash (fun _ => 0.35) + feeMass (endFee i S p) ≤ budget S cash (fun _ => 0.45) := by
  apply le_trans (add_le_add le_rfl ((end_cap p hS).trans (min_le_right _ _)))
  unfold budget
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (cash_pos j)
  unfold supplement extra
  apply le_trans (add_le_add le_rfl (min_le_left _ _))
  norm_num

end Wits.Gaussian.Local.Table
