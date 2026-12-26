/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWP94Covered155_M
public import WitsBenchmark.P94Sheet155All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B155
theorem note155 : Voucher 155 :=
  ⟨A,bill,176,locked,routes,paid,by decide +kernel,span155,Debit.covered155⟩
end Wits.Gaussian.V14.P1B94.Isolated
