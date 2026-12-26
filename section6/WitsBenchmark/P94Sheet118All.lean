/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Sheet118P0_F_M
public import WitsBenchmark.P94Sheet118P66_F_M
public import WitsBenchmark.P94Sheet118R_F
public import WitsBenchmark.BWP94Span118_M

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B118
theorem paid : A.paymentsOK bill = true := (join (f:=(fun h => (A.b h).approved bill)) 78 3 (join (f:=(fun h => (A.b h).approved bill)) 72 6 (join (f:=(fun h => (A.b h).approved bill)) 66 6 (join (f:=(fun h => (A.b h).approved bill)) 60 6 (join (f:=(fun h => (A.b h).approved bill)) 54 6 (join (f:=(fun h => (A.b h).approved bill)) 48 6 (join (f:=(fun h => (A.b h).approved bill)) 42 6 (join (f:=(fun h => (A.b h).approved bill)) 36 6 (join (f:=(fun h => (A.b h).approved bill)) 30 6 (join (f:=(fun h => (A.b h).approved bill)) 24 6 (join (f:=(fun h => (A.b h).approved bill)) 18 6 (join (f:=(fun h => (A.b h).approved bill)) 12 6 (join (f:=(fun h => (A.b h).approved bill)) 6 6 (join (f:=(fun h => (A.b h).approved bill)) 0 6 (by rfl) pay0) pay6) pay12) pay18) pay24) pay30) pay36) pay42) pay48) pay54) pay60) pay66) pay72) pay78)
end B118
end Wits.Gaussian.V14.P1B94.Isolated
