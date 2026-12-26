/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered135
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
theorem note135 : Voucher 135 :=
  ⟨A,bill,158,locked,routes,paid,by decide +kernel,span135,Debit.covered135⟩
end Wits.Gaussian.V14.P1B94.Isolated
