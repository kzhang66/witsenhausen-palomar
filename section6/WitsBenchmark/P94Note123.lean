/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered123
public import WitsBenchmark.P94Sheet122All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B122
theorem note123 : Voucher 123 :=
  ⟨A,bill,148,locked,routes,paid,by decide +kernel,span123,Debit.covered123⟩
end Wits.Gaussian.V14.P1B94.Isolated
