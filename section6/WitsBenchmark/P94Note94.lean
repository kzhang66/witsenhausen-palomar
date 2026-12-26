/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered94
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
theorem note94 : Voucher 94 :=
  ⟨A,bill,125,locked,routes,paid,by decide +kernel,span94,Debit.covered94⟩
end Wits.Gaussian.V14.P1B94.Isolated
