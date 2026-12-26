/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered112
public import WitsBenchmark.P94Sheet112All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B112
theorem note112 : Voucher 112 :=
  ⟨A,bill,139,locked,routes,paid,by decide +kernel,span112,Debit.covered112⟩
end Wits.Gaussian.V14.P1B94.Isolated
