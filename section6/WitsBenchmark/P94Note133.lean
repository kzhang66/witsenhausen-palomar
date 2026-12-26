/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered133
public import WitsBenchmark.P94Sheet132All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B132
theorem note133 : Voucher 133 :=
  ⟨A,bill,157,locked,routes,paid,by decide +kernel,span133,Debit.covered133⟩
end Wits.Gaussian.V14.P1B94.Isolated
