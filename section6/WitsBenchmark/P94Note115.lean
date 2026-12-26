/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered115
public import WitsBenchmark.P94Sheet114All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B114
theorem note115 : Voucher 115 :=
  ⟨A,bill,141,locked,routes,paid,by decide +kernel,span115,Debit.covered115⟩
end Wits.Gaussian.V14.P1B94.Isolated
