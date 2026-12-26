/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Sheet94P0_F
public import WitsBenchmark.P94Sheet94R_F
public import WitsBenchmark.BWP94Span94_M

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B94
theorem paid : A.paymentsOK bill = true := (join (f:=(fun h => (A.b h).approved bill)) 0 11 (by rfl) pay0)
end B94
end Wits.Gaussian.V14.P1B94.Isolated
