/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet151_M

@[expose] public section

/-! ### BWP94Span155 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B155
theorem span155 : inspectAll (fun x => sweep A 155 (27+x)) 149 = true := BW.Span.run0 (by decide +kernel)
end B155
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span156 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B155
theorem span156 : inspectAll (fun x => sweep A 156 (26+x)) 151 = true := BW.Span.run0 (by decide +kernel)
end B155
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span157 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B155
theorem span157 : inspectAll (fun x => sweep A 157 (25+x)) 153 = true := BW.Span.run0 (by decide +kernel)
end B155
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span158 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B155
theorem span158 : inspectAll (fun x => sweep A 158 (24+x)) 154 = true := BW.Span.run0 (by decide +kernel)
end B155
end Wits.Gaussian.V14.P1B94.Isolated
end
