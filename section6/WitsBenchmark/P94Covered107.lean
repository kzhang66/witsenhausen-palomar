/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Cover
public import WitsBenchmark.BWCharges106_M

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Debit
open Wits.Gaussian.V14.Geo.Bare Wits.Gaussian.V14.Geo.OuterTrial.Calc Wits.Gaussian.V14.Geo.Opening.FrontObs
local notation "ℕ" => Nat
set_option maxHeartbeats 850000000
set_option maxRecDepth 65000
set_option Elab.async false
open Wits.Gaussian.V14.P1B94.Isolated.B106
theorem covered107 : Covered A bill 107 :=
  low (by decide) charges107
end Wits.Gaussian.V14.P1B94.Debit
