/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Point
public import WitsBenchmark.P94Bare

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
def swiftTerm (r s a b i : Nat) :=
  let y := Nat.add 3500 (Nat.mul 5 i)
  let p := Nat.add (Nat.mul r (look y)) (Nat.mul s (look (Nat.sub y a)))
  let z := Nat.mul 1000000 (look (Nat.sub b (Nat.add y 5)))
  let w := Nat.add b 177
  Nat.add (Nat.div (Nat.mul (Nat.mul (Nat.mul w w) p) z) (Nat.add p z)) 1
def packedCost (r s a b : Nat) : F :=
  frac (total240 (swiftTerm r s a b)) (200000000*denom)

def swiftMidCost (r s a b : Nat) : F :=
  if a ≤ 1100 ∧ 7100 ≤ b ∧ b ≤ 8204 then packedCost r s a b else fastMidCost r s a b

def shortFull (r s a b : ℕ) := swiftMidCost r s a b + endsCost r s a b

def settled (i j r s a b u : ℕ) : Prop :=
  (stagePrice (i+40) j * (shortFull r s a b).bot + tableBase * (shortFull r s a b).top) *
    1000000 ≤ u * tableBase * (shortFull r s a b).bot

instance (i j r s a b u : ℕ) : Decidable (settled i j r s a b u) := by
  unfold settled
  infer_instance


def Amount (i j u : Nat) : Prop :=
  if j < 145 then Point i j u
  else if j < 147 then Drop.settled i j (Weighted.first i j) (Weighted.second i j) (dCode j) (RangePrice.mark i j) u
  else if j < 149 then settled i j (RangePrice.first i j) (RangePrice.second i j) (dCode j) (RangePrice.mark i j) u
  else settled i j (rCode i j) (sCode i j) (dCode j) (vCode i j) u
def Covered (A : Isolated.Book) (f : Nat → Nat → Nat) (j : Nat) :=
  ∀ i, i < 74 → A.floorIndex j ≤ i → Amount i j (f i j)
theorem low {A : Isolated.Book} {f : Nat → Nat → Nat} {j : Nat} (hj : j < 145)
    (h : ∀ i, i < 74 → A.floorIndex j ≤ i → Point i j (f i j)) : Covered A f j := by
  intro i hi hl
  rw [Amount,if_pos hj]
  exact h i hi hl
theorem range {i j u : Nat} (hl : 147 ≤ j) (hu : j < 149)
    (h : settled i j (RangePrice.first i j) (RangePrice.second i j) (dCode j) (RangePrice.mark i j) u) : Amount i j u := by
  rw [Amount,if_neg (by omega),if_neg (by omega),if_pos hu]
  exact h
theorem high {i j u : Nat} (hl : 149 ≤ j)
    (h : settled i j (rCode i j) (sCode i j) (dCode j) (vCode i j) u) : Amount i j u := by
  rw [Amount,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact h
end Wits.Gaussian.V14.P1B94.Debit
