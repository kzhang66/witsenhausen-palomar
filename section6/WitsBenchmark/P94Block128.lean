/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Note128
public import WitsBenchmark.P94Note129
public import WitsBenchmark.P94Note130
public import WitsBenchmark.P94Note131
public import WitsBenchmark.P94Note132
public import WitsBenchmark.P94Note133
public import WitsBenchmark.P94Note134
public import WitsBenchmark.P94Note135

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
theorem block128 : ∀ j, 128 ≤ j → j < 136 → Voucher j := by
  intro j hl hu
  by_cases e128 : j=128
  · subst j; exact note128
  by_cases e129 : j=129
  · subst j; exact note129
  by_cases e130 : j=130
  · subst j; exact note130
  by_cases e131 : j=131
  · subst j; exact note131
  by_cases e132 : j=132
  · subst j; exact note132
  by_cases e133 : j=133
  · subst j; exact note133
  by_cases e134 : j=134
  · subst j; exact note134
  have e : j=135 := by omega
  subst j
  exact note135
end Wits.Gaussian.V14.P1B94.Isolated
