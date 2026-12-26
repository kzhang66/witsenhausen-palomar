/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRedSites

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
variable {S : Finset ℤ} {i k : ℤ} {r s x : ℕ} {F : ℤ → ℝ}

def mixedPrice (S : Finset ℤ) (i k : ℤ) (r s x : ℕ) :=
  let d := ∑ j ∈ S, lowNat k r j
  let e := ∑ j ∈ S, highNat i k r j
  d+Route.mixed (e-d) (mixedEntry s r) x

theorem add_mixed (hr : r ≤ 35) (hG : R h a < 0.16) (hi : |site i-a| < 0.04)
    (hf : ∀ j ∈ S, Sites.Facing h a (site j) w)
    (hh : ∀ j ∈ S, F j = red k r j ∨ F j = spare h a z (site j))
    (hx : feeMass x ≤ y) (hw : feeCost (mixedEntry s r) ≤ w) :
    feeMass (mixedPrice S i k r s x) ≤ budget S cash F+y*w := by
  apply integer_extra (Finset.sum_le_sum (fun j _ => nat_charges i k r j)) hx hw
  · apply (red_low_sum hr _ _).trans (budget_le (fun j _ => cash_pos j) _)
    intro j hj
    rcases hh j hj with he|he
    · rw [he];exact min_le_left _ _
    rw [he];exact (min_le_right _ _).trans (spare_bounds _ _ _ _).1
  intro hW
  apply (red_high_sum hr _ _ _).trans (budget_le (fun j _ => cash_pos j) _)
  intro j hj
  rw [mixed1]
  split
  next hne =>
    rcases hh j hj with he|he
    · rw [he];exact min_le_left _ _
    rw [he,mixed_full hG (hf j hj) hi hne hW]
    exact min_le_right _ _
  rcases hh j hj with he|he
  · rw [he];exact min_le_left _ _
  rw [he];exact (min_le_right _ _).trans (spare_bounds _ _ _ _).1

theorem outgoing_mixed (hs : 1 < s) (hS : s ≤ 200) (hg : |g-gap s| ≤ 0.04)
    (hc : Continuous h) (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D)
    (hr : r ≤ 35) (hbin : ⌊100*R h (a+g)⌋ = (r:ℤ))
    (hG : R h a < 0.16) (hi : |site i-a| < 0.04)
    (hf : ∀ j ∈ S, a ≤ site j)
    (hF : ∀ j ∈ S, F j = red k r j ∨ F j = spare h a z (site j))
    (hx : feeMass x ≤ y) :
    feeMass (mixedPrice S i k r s x) ≤ budget S cash F+y*rightPart h a :=
  add_mixed hr hG hi (fun j h => Or.inl ⟨hf j h,rfl⟩) hF hx (right_safe hs hS hg hc hD hh a hbin)

theorem incoming_mixed (hs : 1 < s) (hS : s ≤ 200) (hg : |g-gap s| ≤ 0.04)
    (hc : Continuous h) (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D)
    (hr : r ≤ 35) (hbin : ⌊100*R h (a-g)⌋ = (r:ℤ))
    (hG : R h a < 0.16) (hi : |site i-a| < 0.04)
    (hf : ∀ j ∈ S, site j ≤ a)
    (hF : ∀ j ∈ S, F j = red k r j ∨ F j = spare h a z (site j))
    (hx : feeMass x ≤ y) :
    feeMass (mixedPrice S i k r s x) ≤ budget S cash F+y*leftPart h a :=
  add_mixed hr hG hi (fun j h => Or.inr ⟨hf j h,rfl⟩) hF hx (left_safe hs hS hg hc hD hh a hbin)

end Wits.Gaussian.Local.Table
