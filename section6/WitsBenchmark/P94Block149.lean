/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Note149
public import WitsBenchmark.P94Note150
public import WitsBenchmark.P94Note151
public import WitsBenchmark.P94Note152
public import WitsBenchmark.P94Note153
public import WitsBenchmark.P94Note154

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
theorem block149 : ∀ j, 149 ≤ j → j < 155 → Voucher j := by
  intro j hl hu
  by_cases e149 : j=149
  · subst j; exact note149
  by_cases e150 : j=150
  · subst j; exact note150
  by_cases e151 : j=151
  · subst j; exact note151
  by_cases e152 : j=152
  · subst j; exact note152
  by_cases e153 : j=153
  · subst j; exact note153
  have e : j=154 := by omega
  subst j
  exact note154
end Wits.Gaussian.V14.P1B94.Isolated
