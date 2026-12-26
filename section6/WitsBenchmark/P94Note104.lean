/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered104
public import WitsBenchmark.P94Sheet104All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B104
theorem note104 : Voucher 104 :=
  ⟨A,bill,133,locked,routes,paid,by decide +kernel,span104,Debit.covered104⟩
end Wits.Gaussian.V14.P1B94.Isolated
