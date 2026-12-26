/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Note136
public import WitsBenchmark.P94Note137
public import WitsBenchmark.P94Note138
public import WitsBenchmark.P94Note139
public import WitsBenchmark.P94Note140
public import WitsBenchmark.P94Note141

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
theorem block136 : ∀ j, 136 ≤ j → j < 142 → Voucher j := by
  intro j hl hu
  by_cases e136 : j=136
  · subst j; exact note136
  by_cases e137 : j=137
  · subst j; exact note137
  by_cases e138 : j=138
  · subst j; exact note138
  by_cases e139 : j=139
  · subst j; exact note139
  by_cases e140 : j=140
  · subst j; exact note140
  have e : j=141 := by omega
  subst j
  exact note141
end Wits.Gaussian.V14.P1B94.Isolated
