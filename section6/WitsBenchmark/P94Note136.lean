/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered136
public import WitsBenchmark.P94Sheet136All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B136
theorem note136 : Voucher 136 :=
  ⟨A,bill,159,locked,routes,paid,by decide +kernel,span136,Debit.covered136⟩
end Wits.Gaussian.V14.P1B94.Isolated
