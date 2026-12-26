/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered95
public import WitsBenchmark.P94Sheet94All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B94
theorem note95 : Voucher 95 :=
  ⟨A,bill,125,locked,routes,paid,by decide +kernel,span95,Debit.covered95⟩
end Wits.Gaussian.V14.P1B94.Isolated
