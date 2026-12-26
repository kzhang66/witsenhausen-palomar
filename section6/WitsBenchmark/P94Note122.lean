/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered122
public import WitsBenchmark.P94Sheet122All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B122
theorem note122 : Voucher 122 :=
  ⟨A,bill,147,locked,routes,paid,by decide +kernel,span122,Debit.covered122⟩
end Wits.Gaussian.V14.P1B94.Isolated
