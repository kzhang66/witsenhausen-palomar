/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet118

@[expose] public section

/-! ### BWP94Span118 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B118
theorem span118 : inspectAll (fun x => sweep A 118 (64+x)) 80 = true := BW.Span.run0 (by decide +kernel)
end B118
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span119 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B118
theorem span119 : inspectAll (fun x => sweep A 119 (63+x)) 82 = true := BW.Span.run0 (by decide +kernel)
end B118
end Wits.Gaussian.V14.P1B94.Isolated
end
