/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet116

@[expose] public section

/-! ### BWP94Span116 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B116
theorem span116 : inspectAll (fun x => sweep A 116 (66+x)) 76 = true := BW.Span.run0 (by decide +kernel)
end B116
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span117 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B116
theorem span117 : inspectAll (fun x => sweep A 117 (65+x)) 78 = true := BW.Span.run0 (by decide +kernel)
end B116
end Wits.Gaussian.V14.P1B94.Isolated
end
