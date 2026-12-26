/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet132

@[expose] public section

/-! ### BWP94Span132 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B132
theorem span132 : inspectAll (fun x => sweep A 132 (50+x)) 106 = true := BW.Span.run0 (by decide +kernel)
end B132
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span133 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B132
theorem span133 : inspectAll (fun x => sweep A 133 (49+x)) 108 = true := BW.Span.run0 (by decide +kernel)
end B132
end Wits.Gaussian.V14.P1B94.Isolated
end
