/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Note142
public import WitsBenchmark.P94Note143
public import WitsBenchmark.P94Note144
public import WitsBenchmark.P94Note145
public import WitsBenchmark.P94Note146
public import WitsBenchmark.P94Note147
public import WitsBenchmark.P94Note148

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
theorem block142 : ∀ j, 142 ≤ j → j < 149 → Voucher j := by
  intro j hl hu
  by_cases e142 : j=142
  · subst j; exact note142
  by_cases e143 : j=143
  · subst j; exact note143
  by_cases e144 : j=144
  · subst j; exact note144
  by_cases e145 : j=145
  · subst j; exact note145
  by_cases e146 : j=146
  · subst j; exact note146
  by_cases e147 : j=147
  · subst j; exact note147
  have e : j=148 := by omega
  subst j
  exact note148
end Wits.Gaussian.V14.P1B94.Isolated
