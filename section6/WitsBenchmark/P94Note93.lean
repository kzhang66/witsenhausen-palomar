/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered93
public import WitsBenchmark.P94Sheet92All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B92
theorem note93 : Voucher 93 :=
  ⟨A,bill,124,locked,routes,paid,by decide +kernel,span93,Debit.covered93⟩
end Wits.Gaussian.V14.P1B94.Isolated
