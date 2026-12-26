/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Note162
public import WitsBenchmark.P94Note163
public import WitsBenchmark.P94Note164
public import WitsBenchmark.P94Note165
public import WitsBenchmark.P94Note166

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
theorem block162 : ∀ j, 162 ≤ j → j < 167 → Voucher j := by
  intro j hl hu
  by_cases e162 : j=162
  · subst j; exact note162
  by_cases e163 : j=163
  · subst j; exact note163
  by_cases e164 : j=164
  · subst j; exact note164
  by_cases e165 : j=165
  · subst j; exact note165
  have e : j=166 := by omega
  subst j
  exact note166
end Wits.Gaussian.V14.P1B94.Isolated
