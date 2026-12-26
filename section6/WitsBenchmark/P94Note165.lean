/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWP94Covered162_M
public import WitsBenchmark.P94Sheet162All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B162
theorem note165 : Voucher 165 :=
  ⟨A,bill,185,locked,routes,paid,by decide +kernel,span165,Debit.covered165⟩
end Wits.Gaussian.V14.P1B94.Isolated
