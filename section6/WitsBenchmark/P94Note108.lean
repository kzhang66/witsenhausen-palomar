/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered108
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
theorem note108 : Voucher 108 :=
  ⟨A,bill,136,locked,routes,paid,by decide +kernel,span108,Debit.covered108⟩
end Wits.Gaussian.V14.P1B94.Isolated
