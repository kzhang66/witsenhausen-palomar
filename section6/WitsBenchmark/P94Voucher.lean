/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Cover

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

def Voucher (j : Nat) : Prop :=
  ∃ (A : Book) (f : Nat → Nat → Nat) (hi : Nat),
    A.locked = true ∧ A.routesOK = true ∧ A.paymentsOK f = true ∧
    6400+(j+1)^2 < hi^2 ∧
    inspectAll (fun x => sweep A j ((182-j)+x)) (hi-(182-j)) = true ∧
    Debit.Covered A f j
theorem link {a b c : Nat}
    (first : ∀ j, a ≤ j → j < b → Voucher j)
    (second : ∀ j, b ≤ j → j < c → Voucher j) : ∀ j, a ≤ j → j < c → Voucher j := by
  intro j hj hk
  exact if h : j < b then first j hj h else second j (by omega) hk
end Wits.Gaussian.V14.P1B94.Isolated
