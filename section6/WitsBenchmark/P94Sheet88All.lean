/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Sheet88P0_F
public import WitsBenchmark.P94Sheet88R_F
public import WitsBenchmark.BWP94Span88_M

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B88
theorem paid : A.paymentsOK bill = true := (join (f:=(fun h => (A.b h).approved bill)) 0 5 (by rfl) pay0)
end B88
end Wits.Gaussian.V14.P1B94.Isolated
