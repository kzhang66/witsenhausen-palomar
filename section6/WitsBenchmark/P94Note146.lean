/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered146
public import WitsBenchmark.P94Sheet145All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B145
theorem note146 : Voucher 146 :=
  ⟨A,bill,168,locked,routes,paid,by decide +kernel,span146,Debit.covered146⟩
end Wits.Gaussian.V14.P1B94.Isolated
