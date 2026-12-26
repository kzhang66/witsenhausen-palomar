/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Amounts

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
def Point (i j u : Nat) : Prop :=
  (6500 ≤ RangePrice.mark i j ∧ Wide.settled i j (Weighted.first i j) (Weighted.second i j)
    (dCode j) (RangePrice.mark i j) u) ∨
  (6800 ≤ RangePrice.mark i j ∧ Peak.settled i j u)
theorem extend {p : Nat → Prop} {n b : Nat} (h : p n) (t : ∀ k, k < b → n+1 ≤ k → p k) :
    ∀ k, k < b → n ≤ k → p k := by
  intro k hk hn
  rcases Nat.eq_or_lt_of_le hn with eq | lt
  · exact eq ▸ h
  exact t k hk lt
theorem bottom {p : Nat → Prop} : ∀ k, k < 74 → 74 ≤ k → p k := by
  intro k hk hn
  exact False.elim (Nat.not_le.mpr hk hn)
end Wits.Gaussian.V14.P1B94.Debit
