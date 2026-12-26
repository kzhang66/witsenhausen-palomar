/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterBinary

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 16000
set_option Elab.async false
def choice (i j : Nat) : Nat := 
  if j=0 then ([298,299,301,302,303,305,306,307,309,310,311,313,314,315,317,318,319,321,322,323,325,326,328,329,330,332,333,334,336,337,338,340,341,343,344,345,347,348,349,351,353,355,356,358,359,360,362,363,365,366,368,369,370,372,373,375,376,378,379,381] : List Nat).getD i 0 else
  if j=1 then ([311,313,314,315,317,318,319,321,322,323,325,326,328,329,330,332,333,334,336,337,339,340,341,343,344,345,347,348,349,351,352,354,355,356,358,359,360,362,363,365,367,368,370,371,372,374,375,377,378,379,381,382,384,385,387,388,389,391,392,394] : List Nat).getD i 0 else
  if j=2 then ([328,330,331,332,334,335,337,338,339,341,342,344,345,346,348,349,351,352,353,355,356,358,359,360,362,363,365,366,367,369,370,371,373,374,376,377,378,380,381,383,384,386,387,389,390,391,393,394,396,397,398,400,401,403,404,405,407,408,410,411] : List Nat).getD i 0 else
  ([424,425,426,428,431,432,434,435,437,438,440,441,443,444,446,447,449,450,452,453,455,456,458,459,461,462,464,465,467,468,470,471,473,474,476,477,483,485,486,488,489,491,493,494,496,497,499,501,502,504,505,507,509,510,512,513,515,517,518,520,521,523,525,526] : List Nat).getD (i-60) 0

def start (i : Nat) := 10000 + 250*i
def length (A : Nat) := if A ≤ 20000 then 4780 else if A ≤ 26000 then 5100 else if A ≤ 34000 then 5650 else 6100
def level (j : Nat) := if j=0 then 4550 else if j=1 then 4950 else if j=2 then 5450 else 5750
def high (j : Nat) := if j=0 then 4643 else if j=1 then 4858 else if j=2 then 4874 else 5142
def trial (i j : Nat) := 7260 + 15*(i+1) + (if j=0 then 176 else if j=1 then 304 else if j=2 then 464 else 560)
def tick (m : Nat) := 1500 + m*10

def Checked (l A q L v t m n : Nat) : Prop :=
  (0 < loE (jump (A-L) (A+q)+1) ∧ 0 < loE (jump A (A+q)+1)) ∧
  (q % 5 = 0 ∧ m ≤ n ∧ n ≤ 1650 ∧ tick m ≥ 1000+q/5 ∧ v ≥ 1000+tick n) ∧
  (v < 18000 ∧ v ≥ q ∧ 25 < q ∧ q ≤ 5750 ∧ L < A ∧ 0 < l ∧ 0 < A ∧ 0 < L) ∧
  amount l A q L v t (tick m) (tick n)

instance (l A q L v t m n : Nat) : Decidable (Checked l A q L v t m n) := by
  unfold Checked amount source
  infer_instance

def tested (i j : Nat) :=
  Checked (start i) (start i+250) (level j) (length (start i+250))
    (trial i j) (high j) (choice i j) (choice i j + 22)

instance (i j : Nat) : Decidable (tested i j) := by unfold tested;infer_instance

end Wits.Gaussian.V14.Geo.OuterTrial.Calc
