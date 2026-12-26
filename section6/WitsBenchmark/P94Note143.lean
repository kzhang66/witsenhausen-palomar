/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered143
public import WitsBenchmark.P94Sheet142All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B142
theorem note143 : Voucher 143 :=
  ⟨A,bill,165,locked,routes,paid,by decide +kernel,span143,Debit.covered143⟩
end Wits.Gaussian.V14.P1B94.Isolated
