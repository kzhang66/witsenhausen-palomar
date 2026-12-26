/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered140
public import WitsBenchmark.P94Sheet139All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B139
theorem note140 : Voucher 140 :=
  ⟨A,bill,163,locked,routes,paid,by decide +kernel,span140,Debit.covered140⟩
end Wits.Gaussian.V14.P1B94.Isolated
