/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered130
public import WitsBenchmark.P94Sheet130All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B130
theorem note130 : Voucher 130 :=
  ⟨A,bill,154,locked,routes,paid,by decide +kernel,span130,Debit.covered130⟩
end Wits.Gaussian.V14.P1B94.Isolated
