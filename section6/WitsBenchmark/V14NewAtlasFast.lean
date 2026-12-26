/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterGuarded
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 280000000
set_option maxRecDepth 56000
set_option Elab.async false
def finePrice (v y P B : Nat) :=
  let w := if 3300 ≤ y ∧ 710*(P+B) ≤ v*B then v else v+460
  w*w*P*B/(P+B)+1

def fineTerm (r s t u d v i : Nat) :=
  let y := tick i
  finePrice v y (fineP r s t u d y) (1000000 * db (sepB v y))

def fineSum (R S T U : F) (d v m n : Nat) :=
  sumN (fun j => fineTerm (units R) (units S) (units T) (units U) d v (m+j)) (n-m)

def fineTable (A q L v m n : Nat) : F :=
  let R := g 1001*ratio (A-L) (A+q)
  let S := ratio A (A+q)
  let T := ratio (A+1500) (A+q)
  let U := ratio (A+min 3000 q) (A+q)
  frac (fineSum R S T U (q/5) v m n) (100000000*denom) +
    gateTails R S T U (q/5) v m n + side (v-1500) + side (18000-v)
def Window (A q v m n : ℕ) : Prop :=
  (0 < loE (jump (A+1500) (A+q)+1) ∧ 0 < loE (jump (A+min 3000 q) (A+q)+1)) ∧
  (1500 ≤ q ∧ 6000 ≤ v ∧ m ≤ n ∧ n ≤ 1650 ∧ tick n ≥ max 1600 (1000+q/5) ∧ v ≥ 1000+tick m)

instance (A q v m n : ℕ) : Decidable (Window A q v m n) := by
  unfold Window; infer_instance

def allowance (l A q L v m n : ℕ) :=
  charge (l+q-25) (l+v-25) + common (A+v+25) + k 25 * fineTable A q L v m n -
    reward (A+q) (A+v+25)

namespace Roof
def thousand (x : F) := 1000*x.top/x.bot
def root (x : F) := Nat.sqrt (1000000*x.top/x.bot)
def first (a r : F) := thousand a + root r
def height (a r : F) := (thousand a+1) + (root r+1)
def offset (r : ℕ) : F := hiH r - g r
def target (r : ℕ) (B : F) : F :=
  B + hiH r * hiH r - (k 25 + g r * hiH r)
def guess (r : ℕ) (B : F) : ℕ := first (offset r) (target r B)
def adjusted (r : ℕ) (B : F) : F :=
  target r B + charge r (r+guess r B)
def roof (r : ℕ) (B : F) : ℕ :=
  max (guess r B) (height (offset r) (adjusted r B))
end Roof
def endpoint (j : ℕ) := 25*(j+1)
def signal (s j x : ℕ) := 5980 + 15*(s+1)+8*(j+1)-x
def riskUnits (s j : Nat) := min
  (if s < 5 then 6400 else if s < 7 then 6800 else 8800)
  (if s < 60 then if 198 ≤ j then 6400 else if 182 ≤ j then 8000 else 8800 else 8800)
def len (s b : ℕ) := if b=5 then 2700 else if b=7 then 3650 else Calc.length (Calc.start s+250)
def delta (b : ℕ) := if b=5 then 250 else if b=7 then 150 else 0
def height (s j : ℕ) :=
  Nat.sqrt (625*(riskUnits s j+(j+1)*(j+1)))+1
def total (B : Calc.F) (r t : ℕ) :=
  B + Calc.g t*Calc.g t + Calc.hiH r * Calc.g (r+2*t) +
    Calc.charge r (r+t) - Calc.common (r+t)

def paid (B : Calc.F) (r t : ℕ) := Roof.root (total B r t)+1
def Price (s j r t : ℕ) (B : Calc.F) : Prop :=
  paid B r (height s j) ≤ t ∨ Roof.roof r B ≤ t

instance (s j r t : ℕ) (B : Calc.F) : Decidable (Price s j r t B) := by
  unfold Price
  infer_instance

def PaidAt (s j l A q L v m n t : ℕ) : Prop :=
  Calc.Guarded l A q L v ∧ Window A q v m n ∧
  Price s j (l+q-25) t (allowance l A q L v m n)

instance (s j l A q L v m n t : ℕ) : Decidable (PaidAt s j l A q L v m n t) := by
  unfold PaidAt
  infer_instance

def Bill (s b j m n t : ℕ) : Prop :=
  PaidAt s j (Calc.start s) (Calc.start s+250) (endpoint j) (len s b)
    (signal s j (delta b)) m n t

instance (s b j m n t : ℕ) : Decidable (Bill s b j m n t) := by unfold Bill;infer_instance
end Wits.Gaussian.V14.Geo.OuterTrial.Calc.Quick
