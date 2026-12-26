/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered141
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
theorem note141 : Voucher 141 :=
  ⟨A,bill,163,locked,routes,paid,by decide +kernel,span141,Debit.covered141⟩
end Wits.Gaussian.V14.P1B94.Isolated
