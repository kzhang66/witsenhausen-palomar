/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered117
public import WitsBenchmark.P94Sheet116All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B116
theorem note117 : Voucher 117 :=
  ⟨A,bill,143,locked,routes,paid,by decide +kernel,span117,Debit.covered117⟩
end Wits.Gaussian.V14.P1B94.Isolated
