/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered121
public import WitsBenchmark.P94Sheet120All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B120
theorem note121 : Voucher 121 :=
  ⟨A,bill,146,locked,routes,paid,by decide +kernel,span121,Debit.covered121⟩
end Wits.Gaussian.V14.P1B94.Isolated
