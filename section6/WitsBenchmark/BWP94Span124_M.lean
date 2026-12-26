/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet124

@[expose] public section

/-! ### BWP94Span124 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B124
theorem span124 : inspectAll (fun x => sweep A 124 (58+x)) 91 = true := BW.Span.run0 (by decide +kernel)
end B124
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span125 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B124
theorem span125 : inspectAll (fun x => sweep A 125 (57+x)) 93 = true := BW.Span.run0 (by decide +kernel)
end B124
end Wits.Gaussian.V14.P1B94.Isolated
end
