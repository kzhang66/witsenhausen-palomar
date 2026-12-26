/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Sheet98P0_F_M
public import WitsBenchmark.P94Sheet98R_F
public import WitsBenchmark.BWP94Span98_M

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B98
theorem paid : A.paymentsOK bill = true := (join (f:=(fun h => (A.b h).approved bill)) 16 7 (join (f:=(fun h => (A.b h).approved bill)) 0 16 (by rfl) pay0) pay16)
end B98
end Wits.Gaussian.V14.P1B94.Isolated
