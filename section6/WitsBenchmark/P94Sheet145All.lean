/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Sheet145P0_F_M
public import WitsBenchmark.P94Sheet145R_F
public import WitsBenchmark.BWP94Span145_M

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B145
theorem paid : A.paymentsOK bill = true := (join (f:=(fun h => (A.b h).approved bill)) 24 4 (join (f:=(fun h => (A.b h).approved bill)) 20 4 (join (f:=(fun h => (A.b h).approved bill)) 16 4 (join (f:=(fun h => (A.b h).approved bill)) 12 4 (join (f:=(fun h => (A.b h).approved bill)) 8 4 (join (f:=(fun h => (A.b h).approved bill)) 4 4 (join (f:=(fun h => (A.b h).approved bill)) 0 4 (by rfl) pay0) pay4) pay8) pay12) pay16) pay20) pay24)
end B145
end Wits.Gaussian.V14.P1B94.Isolated
