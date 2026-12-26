/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureAssess

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price
set_option maxHeartbeats 320000000
set_option maxRecDepth 16000
set_option Elab.async false

def pairStep (x n : Nat) (a b : Nat × Nat) : Nat × Nat :=
  (x*b.1+100000000*(n+1)*a.1,x*b.2+100000000*(n+1)*a.2)

def convertPair (x : Nat) : Nat → (Nat × Nat) × (Nat × Nat)
  | 0 => ((1,0),(x,2000))
  | n+1 =>
    let r := convertPair x n
    (r.2,pairStep x n r.1 r.2)

def Accurate (j : Nat) : Prop :=
  let x := 16400+50*j
  let a := (convertPair x 71).1
  0 < a.2 ∧ (x*scale+2000*mmean j)*a.2 ≤ 2000*scale*a.1

instance (j : Nat) : Decidable (Accurate j) := by unfold Accurate;infer_instance

theorem all_means : ∀ i : Fin 272, Accurate i := by decide +kernel

end Wits.Gaussian.V14.Saving.Hard.Price
