/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP81ArcLedger
public import WitsBenchmark.CP52Digits
public import WitsBenchmark.CP81Mask

@[expose] public section

namespace Wits.Gaussian.V14.Phase.Masked
set_option maxRecDepth 60000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 5000
set_option Elab.async false
set_option autoImplicit false
set_option simprocs false

def decode (d : Nat) :=
  let v := take (drop7 d 0) 1
  let h := receiverNode v
  (h,decide (0 < denRead7 v ∧ h ≤ hlimit))

theorem decode_eq : decode = decode7 := by
  funext d; unfold decode decode7 cell7; rw [take_eq]

def check : Nat → Nat → Nat → Nat → Nat × Nat × Bool
  | 0,_,_,_ => (0,0,false)
  | b+1,k,n,d =>
    if n == 1 then
      let g := decode d
      (receiverSymbol 1 g.1,receiverSymbol k g.1,g.2)
    else
      let l := n >>> 1
      let a := check b k l (take d l)
      let z := check b (k+l) (n-l) (drop7 d l)
      (z.1 + slide7 a.1 (n-l),z.2.1 + slide7 a.2.1 (n-l),a.2.2 && z.2.2)

theorem check_eq (b k n d : Nat) : check b k n d = check7 b k n d := by
  induction b generalizing k n d with
  | zero => rfl
  | succ b ih => simp only [check,check7,ih,take_eq,decode_eq]

def receiver (d : Nat) := check 16 0 16201 (take (drop7 d 2004) 16201)

theorem receiver_eq (d : Nat) : receiver d = receiverCheck7 d := by
  unfold receiver receiverCheck7 scanD7; rw [check_eq,take_eq]

end Wits.Gaussian.V14.Phase.Masked

namespace Wits.Gaussian.V14.Phase.Twin.Finish
open Wits.Gaussian.V14.Phase
set_option maxRecDepth 60000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 5000
set_option Elab.async false
set_option autoImplicit false

theorem accepted : receiverCheck7 total = (H,K,true) := by
  rw [← HM_eq,← Masked.receiver_eq]; decide +kernel


end Wits.Gaussian.V14.Phase.Twin.Finish
