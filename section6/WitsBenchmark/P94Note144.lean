/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered144
public import WitsBenchmark.P94Sheet142All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B142
theorem note144 : Voucher 144 :=
  ⟨A,bill,166,locked,routes,paid,by decide +kernel,span144,Debit.covered144⟩
end Wits.Gaussian.V14.P1B94.Isolated
