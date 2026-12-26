/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered107
public import WitsBenchmark.P94Sheet106All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B106
theorem note107 : Voucher 107 :=
  ⟨A,bill,135,locked,routes,paid,by decide +kernel,span107,Debit.covered107⟩
end Wits.Gaussian.V14.P1B94.Isolated
