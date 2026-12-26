/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet142

@[expose] public section

/-! ### BWP94Span142 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B142
theorem span142 : inspectAll (fun x => sweep A 142 (40+x)) 124 = true := BW.Span.run0 (by decide +kernel)
end B142
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span143 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B142
theorem span143 : inspectAll (fun x => sweep A 143 (39+x)) 126 = true := BW.Span.run0 (by decide +kernel)
end B142
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span144 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B142
theorem span144 : inspectAll (fun x => sweep A 144 (38+x)) 128 = true := BW.Span.run0 (by decide +kernel)
end B142
end Wits.Gaussian.V14.P1B94.Isolated
end
