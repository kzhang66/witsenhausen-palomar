/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet130

@[expose] public section

/-! ### BWP94Span130 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem span130 : inspectAll (fun x => sweep A 130 (52+x)) 102 = true := BW.Span.run0 (by decide +kernel)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span131 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem span131 : inspectAll (fun x => sweep A 131 (51+x)) 104 = true := BW.Span.run0 (by decide +kernel)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end
