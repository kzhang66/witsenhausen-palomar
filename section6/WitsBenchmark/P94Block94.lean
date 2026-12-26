/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Note94
public import WitsBenchmark.P94Note95
public import WitsBenchmark.P94Note96
public import WitsBenchmark.P94Note97
public import WitsBenchmark.P94Note98
public import WitsBenchmark.P94Note99
public import WitsBenchmark.P94Note100
public import WitsBenchmark.P94Note101
public import WitsBenchmark.P94Note102
public import WitsBenchmark.P94Note103
public import WitsBenchmark.P94Note104
public import WitsBenchmark.P94Note105

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
theorem block94 : ∀ j, 94 ≤ j → j < 106 → Voucher j := by
  intro j hl hu
  by_cases e94 : j=94
  · subst j; exact note94
  by_cases e95 : j=95
  · subst j; exact note95
  by_cases e96 : j=96
  · subst j; exact note96
  by_cases e97 : j=97
  · subst j; exact note97
  by_cases e98 : j=98
  · subst j; exact note98
  by_cases e99 : j=99
  · subst j; exact note99
  by_cases e100 : j=100
  · subst j; exact note100
  by_cases e101 : j=101
  · subst j; exact note101
  by_cases e102 : j=102
  · subst j; exact note102
  by_cases e103 : j=103
  · subst j; exact note103
  by_cases e104 : j=104
  · subst j; exact note104
  have e : j=105 := by omega
  subst j
  exact note105
end Wits.Gaussian.V14.P1B94.Isolated
