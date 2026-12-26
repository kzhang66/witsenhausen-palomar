/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet106_M

@[expose] public section

/-! ### BWP94Span108 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B108
theorem span108 : inspectAll (fun x => sweep A 108 (74+x)) 62 = true := BW.Span.run0 (by decide +kernel)
end B108
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span109 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B108
theorem span109 : inspectAll (fun x => sweep A 109 (73+x)) 64 = true := BW.Span.run0 (by decide +kernel)
end B108
end Wits.Gaussian.V14.P1B94.Isolated
end
