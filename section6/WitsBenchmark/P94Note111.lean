/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered111
public import WitsBenchmark.P94Sheet110All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B110
theorem note111 : Voucher 111 :=
  ⟨A,bill,138,locked,routes,paid,by decide +kernel,span111,Debit.covered111⟩
end Wits.Gaussian.V14.P1B94.Isolated
