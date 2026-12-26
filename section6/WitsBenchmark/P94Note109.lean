/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered109
public import WitsBenchmark.P94Sheet108All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B108
theorem note109 : Voucher 109 :=
  ⟨A,bill,137,locked,routes,paid,by decide +kernel,span109,Debit.covered109⟩
end Wits.Gaussian.V14.P1B94.Isolated
