/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet114

@[expose] public section

/-! ### BWP94Span114 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B114
theorem span114 : inspectAll (fun x => sweep A 114 (68+x)) 73 = true := BW.Span.run0 (by decide +kernel)
end B114
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span115 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B114
theorem span115 : inspectAll (fun x => sweep A 115 (67+x)) 74 = true := BW.Span.run0 (by decide +kernel)
end B114
end Wits.Gaussian.V14.P1B94.Isolated
end
