/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered124
public import WitsBenchmark.P94Sheet124All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B124
theorem note124 : Voucher 124 :=
  ⟨A,bill,149,locked,routes,paid,by decide +kernel,span124,Debit.covered124⟩
end Wits.Gaussian.V14.P1B94.Isolated
