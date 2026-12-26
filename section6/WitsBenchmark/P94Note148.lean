/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered147_M
public import WitsBenchmark.P94Sheet147All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B147
theorem note148 : Voucher 148 :=
  ⟨A,bill,170,locked,routes,paid,by decide +kernel,span148,Debit.covered148⟩
end Wits.Gaussian.V14.P1B94.Isolated
