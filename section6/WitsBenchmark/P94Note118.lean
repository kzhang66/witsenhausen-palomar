/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered118
public import WitsBenchmark.P94Sheet118All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B118
theorem note118 : Voucher 118 :=
  ⟨A,bill,144,locked,routes,paid,by decide +kernel,span118,Debit.covered118⟩
end Wits.Gaussian.V14.P1B94.Isolated
