/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Block86
public import WitsBenchmark.P94Block94
public import WitsBenchmark.P94Block106
public import WitsBenchmark.P94Block118
public import WitsBenchmark.P94Block128
public import WitsBenchmark.P94Block136
public import WitsBenchmark.P94Block142
public import WitsBenchmark.P94Block149
public import WitsBenchmark.P94Block155
public import WitsBenchmark.P94Block162

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
theorem all_vouchers : ∀ j, 86 ≤ j → j < 167 → Voucher j := (link (link (link (link (link (link (link (link (link block86 block94) block106) block118) block128) block136) block142) block149) block155) block162)
end Wits.Gaussian.V14.P1B94.Isolated
