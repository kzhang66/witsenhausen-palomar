/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Covered127
public import WitsBenchmark.P94Sheet126All
public import WitsBenchmark.P94Voucher

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false

open B126
theorem note127 : Voucher 127 :=
  ⟨A,bill,151,locked,routes,paid,by decide +kernel,span127,Debit.covered127⟩
end Wits.Gaussian.V14.P1B94.Isolated
