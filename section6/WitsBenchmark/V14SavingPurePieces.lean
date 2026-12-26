/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCharge

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

def portion (f : Nat → Nat) (s : Nat) := blockTotal (fun i => f (s+i)) 500

theorem stitch (f : Nat → Nat) (a d : Nat) :
    blockTotal f (a+d) = blockTotal f a + blockTotal (fun i => f (a+i)) d := by
  induction d with
  | zero => simp [blockTotal]
  | succ d ih => rw [← Nat.add_assoc,blockTotal,ih,blockTotal,Nat.add_assoc]

theorem stitch_all (f : Nat → Nat) :
    blockTotal f 2000 = portion f 0 + portion f 500 + portion f 1000 + portion f 1500 := by
  rw [stitch f 1500 500,stitch f 1000 500,stitch f 500 500]
  simp only [portion,Nat.zero_add]

def Priced (m l p j cut : Nat) (f : Nat → Nat × Nat) : Prop :=
   lowEnough l j cut ∧ fits p j (blockTotal (spread m l j cut f) 2000)

theorem priced_join {m l p j cut a b c d : Nat} {f : Nat → Nat × Nat}
    (hl : lowEnough l j cut)
    (h₁ : portion (spread m l j cut f) 0 = a)
    (h₂ : portion (spread m l j cut f) 500 = b)
    (h₃ : portion (spread m l j cut f) 1000 = c)
    (h₄ : portion (spread m l j cut f) 1500 = d)
    (h₅ : fits p j (a+b+c+d)) : Priced m l p j cut f := by
  refine ⟨hl,?_⟩
  rw [stitch_all,h₁,h₂,h₃,h₄]
  exact h₅

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
