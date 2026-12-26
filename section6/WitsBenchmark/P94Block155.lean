/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Note155
public import WitsBenchmark.P94Note156
public import WitsBenchmark.P94Note157
public import WitsBenchmark.P94Note158
public import WitsBenchmark.P94Note159
public import WitsBenchmark.P94Note160
public import WitsBenchmark.P94Note161

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
theorem block155 : ∀ j, 155 ≤ j → j < 162 → Voucher j := by
  intro j hl hu
  by_cases e155 : j=155
  · subst j; exact note155
  by_cases e156 : j=156
  · subst j; exact note156
  by_cases e157 : j=157
  · subst j; exact note157
  by_cases e158 : j=158
  · subst j; exact note158
  by_cases e159 : j=159
  · subst j; exact note159
  by_cases e160 : j=160
  · subst j; exact note160
  have e : j=161 := by omega
  subst j
  exact note161
end Wits.Gaussian.V14.P1B94.Isolated
