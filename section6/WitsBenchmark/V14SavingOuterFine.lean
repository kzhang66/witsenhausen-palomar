/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterSelection

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 480000000
set_option maxRecDepth 32000
set_option Elab.async false

def units (w : F) : Nat := w.top * 1000000 / w.bot + 1

def db (x : Nat) := 399 * hiE (x*x)
def denom := 1000000000 * Q
def sepB (v y : Nat) := max (y-v) (v-(y+10))

def fineP (r s t u d y : Nat) :=
  r * db y + s * db (y-300) + t * db (y-600) + u * db (y-d)

def finePrice (v y P B : Nat) :=
  let w := if 3300 ≤ y ∧ 700*(P+B) ≤ v*B then v else v+460
  w*w*P*B/(P+B)+1

def fineTerm (r s t u d v i : Nat) :=
  let y := tick i
  finePrice v y (fineP r s t u d y) (1000000 * db (sepB v y))

def sumN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumN f n + f n

def fineSum (R S T U : F) (d v m n : Nat) :=
  sumN (fun j => fineTerm (units R) (units S) (units T) (units U) d v (m+j)) (n-m)

def gateTails (R S T U : F) (d v m n : Nat) :=
  g (v+460)*g (v+460) * (tailPrice (v-tick m) + R * tailPrice (tick n) +
    S * tailPrice (tick n-300) + T * tailPrice (tick n-600) + U * tailPrice (tick n-d))

def fineTable (A q L v m n : Nat) : F :=
  let R := g 1001*ratio (A-L) (A+q)
  let S := ratio A (A+q)
  let T := ratio (A+1500) (A+q)
  let U := ratio (A+3000) (A+q)
  frac (fineSum R S T U (q/5) v m n) (100000000*denom) +
    gateTails R S T U (q/5) v m n + side (v-1500) + side (18000-v)

def refined (l A q L v t m n : Nat) : Prop :=
  (0 < loE (jump (A+1500) (A+q)+1) ∧ 0 < loE (jump (A+3000) (A+q)+1)) ∧
  (3000 ≤ q ∧ 7000 ≤ v ∧ m ≤ n ∧ n ≤ 1650 ∧ tick n ≥ 1000+q/5 ∧ v ≥ 1000+tick m) ∧
  source (l+q-25) (l+v-25) (A+q) (A+v+25) (l+q) (l+q+t)
    (fineTable A q L v m n + frac 862 10000)

instance (l A q L v t m n : Nat) : Decidable (refined l A q L v t m n) := by
  unfold refined source
  infer_instance

def window (i : Nat) : Nat × Nat :=
  if i < 40 then (0,0) else if i < 46 then (0,10)
  else if i < 51 then (5,20) else if i < 55 then (15,30)
  else if i < 58 then (30,35) else if i = 58 then (50,45)
  else if i = 59 then (85,65)
  else if i < 99 then (0,0) else if i < 110 then (0,10)
  else if i < 117 then (5,20) else if i < 121 then (15,30)
  else if i < 123 then (30,35) else (50,45)

def fine (i j : Nat) :=
  refined (start i) (start i+250) (level j) (length (start i+250))
    (trial i j) (high j) (choice i j - (window i).1) (choice i j + (window i).2)

instance (i j : Nat) : Decidable (fine i j) := by unfold fine;infer_instance

end Wits.Gaussian.V14.Geo.OuterTrial.Calc
