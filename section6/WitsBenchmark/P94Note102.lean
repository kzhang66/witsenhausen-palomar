/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered102
public import WitsBenchmark.P94Sheet102All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B102
theorem note102 : Voucher 102 :=
  ⟨A,bill,131,locked,routes,paid,by decide +kernel,span102,Debit.covered102⟩
end Wits.Gaussian.V14.P1B94.Isolated
