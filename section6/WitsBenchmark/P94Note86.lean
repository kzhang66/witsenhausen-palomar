/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered86
public import WitsBenchmark.P94Sheet86All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B86
theorem note86 : Voucher 86 :=
  ⟨A,bill,119,locked,routes,paid,by decide +kernel,span86,Debit.covered86⟩
end Wits.Gaussian.V14.P1B94.Isolated
