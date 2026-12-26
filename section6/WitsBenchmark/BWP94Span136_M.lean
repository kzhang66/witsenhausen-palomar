/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet136

@[expose] public section

/-! ### BWP94Span136 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B136
theorem span136 : inspectAll (fun x => sweep A 136 (46+x)) 113 = true := BW.Span.run0 (by decide +kernel)
end B136
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span137 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B136
theorem span137 : inspectAll (fun x => sweep A 137 (45+x)) 115 = true := BW.Span.run0 (by decide +kernel)
end B136
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span138 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B136
theorem span138 : inspectAll (fun x => sweep A 138 (44+x)) 117 = true := BW.Span.run0 (by decide +kernel)
end B136
end Wits.Gaussian.V14.P1B94.Isolated
end
