/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered88
public import WitsBenchmark.P94Sheet88All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B88
theorem note88 : Voucher 88 :=
  ⟨A,bill,120,locked,routes,paid,by decide +kernel,span88,Debit.covered88⟩
end Wits.Gaussian.V14.P1B94.Isolated
