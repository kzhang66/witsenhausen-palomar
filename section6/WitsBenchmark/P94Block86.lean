/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Note86
public import WitsBenchmark.P94Note87
public import WitsBenchmark.P94Note88
public import WitsBenchmark.P94Note89
public import WitsBenchmark.P94Note90
public import WitsBenchmark.P94Note91
public import WitsBenchmark.P94Note92
public import WitsBenchmark.P94Note93

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
theorem block86 : ∀ j, 86 ≤ j → j < 94 → Voucher j := by
  intro j hl hu
  by_cases e86 : j=86
  · subst j; exact note86
  by_cases e87 : j=87
  · subst j; exact note87
  by_cases e88 : j=88
  · subst j; exact note88
  by_cases e89 : j=89
  · subst j; exact note89
  by_cases e90 : j=90
  · subst j; exact note90
  by_cases e91 : j=91
  · subst j; exact note91
  by_cases e92 : j=92
  · subst j; exact note92
  have e : j=93 := by omega
  subst j
  exact note93
end Wits.Gaussian.V14.P1B94.Isolated
