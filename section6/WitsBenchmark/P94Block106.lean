/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Note106
public import WitsBenchmark.P94Note107
public import WitsBenchmark.P94Note108
public import WitsBenchmark.P94Note109
public import WitsBenchmark.P94Note110
public import WitsBenchmark.P94Note111
public import WitsBenchmark.P94Note112
public import WitsBenchmark.P94Note113
public import WitsBenchmark.P94Note114
public import WitsBenchmark.P94Note115
public import WitsBenchmark.P94Note116
public import WitsBenchmark.P94Note117

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
theorem block106 : ∀ j, 106 ≤ j → j < 118 → Voucher j := by
  intro j hl hu
  by_cases e106 : j=106
  · subst j; exact note106
  by_cases e107 : j=107
  · subst j; exact note107
  by_cases e108 : j=108
  · subst j; exact note108
  by_cases e109 : j=109
  · subst j; exact note109
  by_cases e110 : j=110
  · subst j; exact note110
  by_cases e111 : j=111
  · subst j; exact note111
  by_cases e112 : j=112
  · subst j; exact note112
  by_cases e113 : j=113
  · subst j; exact note113
  by_cases e114 : j=114
  · subst j; exact note114
  by_cases e115 : j=115
  · subst j; exact note115
  by_cases e116 : j=116
  · subst j; exact note116
  have e : j=117 := by omega
  subst j
  exact note117
end Wits.Gaussian.V14.P1B94.Isolated
