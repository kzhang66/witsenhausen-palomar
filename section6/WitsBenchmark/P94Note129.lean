/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered129
public import WitsBenchmark.P94Sheet128All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B128
theorem note129 : Voucher 129 :=
  ⟨A,bill,153,locked,routes,paid,by decide +kernel,span129,Debit.covered129⟩
end Wits.Gaussian.V14.P1B94.Isolated
