/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered98
public import WitsBenchmark.P94Sheet98All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B98
theorem note98 : Voucher 98 :=
  ⟨A,bill,128,locked,routes,paid,by decide +kernel,span98,Debit.covered98⟩
end Wits.Gaussian.V14.P1B94.Isolated
