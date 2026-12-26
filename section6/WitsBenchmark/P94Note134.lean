/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered134
public import WitsBenchmark.P94Sheet134All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B134
theorem note134 : Voucher 134 :=
  ⟨A,bill,157,locked,routes,paid,by decide +kernel,span134,Debit.covered134⟩
end Wits.Gaussian.V14.P1B94.Isolated
