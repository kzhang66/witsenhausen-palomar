/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet110_M

@[expose] public section

/-! ### BWP94Span112 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B112
theorem span112 : inspectAll (fun x => sweep A 112 (70+x)) 69 = true := BW.Span.run0 (by decide +kernel)
end B112
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span113 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B112
theorem span113 : inspectAll (fun x => sweep A 113 (69+x)) 71 = true := BW.Span.run0 (by decide +kernel)
end B112
end Wits.Gaussian.V14.P1B94.Isolated
end
