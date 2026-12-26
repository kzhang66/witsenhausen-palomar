/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.P94Note118
public import WitsBenchmark.P94Note119
public import WitsBenchmark.P94Note120
public import WitsBenchmark.P94Note121
public import WitsBenchmark.P94Note122
public import WitsBenchmark.P94Note123
public import WitsBenchmark.P94Note124
public import WitsBenchmark.P94Note125
public import WitsBenchmark.P94Note126
public import WitsBenchmark.P94Note127

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
theorem block118 : ∀ j, 118 ≤ j → j < 128 → Voucher j := by
  intro j hl hu
  by_cases e118 : j=118
  · subst j; exact note118
  by_cases e119 : j=119
  · subst j; exact note119
  by_cases e120 : j=120
  · subst j; exact note120
  by_cases e121 : j=121
  · subst j; exact note121
  by_cases e122 : j=122
  · subst j; exact note122
  by_cases e123 : j=123
  · subst j; exact note123
  by_cases e124 : j=124
  · subst j; exact note124
  by_cases e125 : j=125
  · subst j; exact note125
  by_cases e126 : j=126
  · subst j; exact note126
  have e : j=127 := by omega
  subst j
  exact note127
end Wits.Gaussian.V14.P1B94.Isolated
