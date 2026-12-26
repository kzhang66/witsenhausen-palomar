/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracAnyPrice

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
variable {s i : ℕ} {p q : ℕ}

def topMass (m : ℝ) := ⌊m*10^11⌋₊
def pickGap (s : ℕ) (g : ℝ) := if g=gap s then s else s+1
def capPrice (s : ℕ) (m n g : ℝ) :=
  due (pickGap s g) (topMass m) (topMass n)

theorem mass_ceil (hm : 0 ≤ m) : (topMass m:ℝ)/10^11 ≤ m := by
  rw [topMass,div_le_iff₀ (by norm_num : (0:ℝ)<10^11)]
  exact Nat.floor_le (by positivity)

theorem mass_under (hp : (p:ℝ)/10^11 ≤ m) : p ≤ topMass m :=
  Nat.le_floor ((div_le_iff₀ (by norm_num : (0:ℝ)<10^11)).mp hp)

theorem lookup_at (hi : i=s ∨ i=s+1) : pickGap s (gap i) = i := by
  rcases hi with rfl|hi
  · exact if_pos rfl
  rw [hi,pickGap,if_neg]
  rw [step_up];linarith

theorem cap_at (hi : i=s ∨ i=s+1) (m n : ℝ) :
    capPrice s m n (gap i) = due i (topMass m) (topMass n) := by
  rw [capPrice,lookup_at hi]

theorem cap_over (hi : i=s ∨ i=s+1) (hp : (p:ℝ)/10^11 ≤ m) (hq : (q:ℝ)/10^11 ≤ n) :
    due i p q ≤ capPrice s m n (gap i) := by
  rw [cap_at hi]
  exact due_increases _ (mass_under hp) (mass_under hq)

theorem cap_expected (hs : 88 ≤ s) (hS : s+1 ≤ 200) (hg : knot0 g = gap s)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hc : Continuous h) (hD : 0 ≤ D)
    (hh : ∀ y, |h y| ≤ 2*|y|+D) (z : ℝ) (hgap : 4.6 ≤ g) :
    (∫ t, capPrice s m n (move (z+g) t-move z t) ∂uniform) ≤
      m*rightPart h z+n*leftPart h (z+g) := by
  apply all_knots hs hS hg hm hn _ _ _ hc hD hh z hgap
  · rw [cap_at (Or.inl rfl : s=s ∨ s=s+1)]
    exact due_payable hs (by omega) (mass_ceil hm) (mass_ceil hn)
  rw [cap_at (Or.inr rfl : s+1=s ∨ s+1=s+1)]
  exact due_payable (by omega) hS (mass_ceil hm) (mass_ceil hn)

end Wits.Gaussian.Local.Table
