/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMixInteger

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
variable {S : Finset ℤ} {i k j : ℤ} {r : ℕ}

def red (k : ℤ) (r : ℕ) (j : ℤ) := profileD (r/100) |site j-site k|
def dUnit (k : ℤ) (r : ℕ) (j : ℤ) := profileInt r (j-k).natAbs
def cash (j : ℤ) := feeMass (pointMass j)
def lowNat (k : ℤ) (r : ℕ) (j : ℤ) :=
  Route.pay (pointMass j) (min (dUnit k r j) 35000000)
def highNat (i k : ℤ) (r : ℕ) (j : ℤ) :=
  if |j-i| ≤ 89 then Route.pay (pointMass j) (min (dUnit k r j) 45000000)
  else lowNat k r j

theorem cash_pos (j : ℤ) : 0 ≤ cash j := by unfold cash feeMass;positivity

theorem nat_charges (i k : ℤ) (r : ℕ) (j : ℤ) :
    lowNat k r j ≤ highNat i k r j := by
  rw [highNat];split
  · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (min_le_min le_rfl (by decide)))
  exact le_rfl

theorem cost_min (a b : ℕ) : feeCost (min a b) = min (feeCost a) (feeCost b) := by
  rw [feeCost,feeCost,feeCost,Nat.cast_min,min_div_div_right (by norm_num : (0:ℝ)≤10^8)]

theorem low_red (hr : r ≤ 35) (k j : ℤ) :
    feeMass (lowNat k r j) ≤ cash j * mixed0 (red k r) j := by
  refine le_trans (Route.pay_bound _ _) (mul_le_mul_of_nonneg_left ?_ (cash_pos j))
  change feeCost (min (dUnit k r j) 35000000) ≤ min (red k r j) 0.35
  rw [cost_min]
  exact min_le_min (exact_site hr k j) (by norm_num [feeCost])

theorem high_red (hr : r ≤ 35) (i k j : ℤ) :
    feeMass (highNat i k r j) ≤ cash j * mixed1 (red k r) i j := by
  rw [highNat,mixed1]
  split
  · refine le_trans (Route.pay_bound _ _) (mul_le_mul_of_nonneg_left ?_ (cash_pos j))
    change feeCost (min (dUnit k r j) 45000000) ≤ min (red k r j) 0.45
    rw [cost_min]
    exact min_le_min (exact_site hr k j) (by norm_num [feeCost])
  exact low_red hr _ _

theorem cash_sum (S : Finset ℤ) (A : ℤ → ℕ) :
    feeMass (∑ j ∈ S, A j) = ∑ j ∈ S, feeMass (A j) := by
  simp only [feeMass,Nat.cast_sum,Finset.sum_div]

theorem red_low_sum (hr : r ≤ 35) (k : ℤ) (S : Finset ℤ) :
    feeMass (∑ j ∈ S, lowNat k r j) ≤ budget S cash (mixed0 (red k r)) := by
  rw [cash_sum];exact Finset.sum_le_sum fun _ _ => low_red hr _ _

theorem red_high_sum (hr : r ≤ 35) (i k : ℤ) (S : Finset ℤ) :
    feeMass (∑ j ∈ S, highNat i k r j) ≤ budget S cash (mixed1 (red k r) i) := by
  rw [cash_sum];exact Finset.sum_le_sum fun _ _ => high_red hr _ _ _

end Wits.Gaussian.Local.Table
