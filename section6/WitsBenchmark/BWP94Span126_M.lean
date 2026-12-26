/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet126

@[expose] public section

/-! ### BWP94Span126 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B126
theorem span126 : inspectAll (fun x => sweep A 126 (56+x)) 95 = true := BW.Span.run0 (by decide +kernel)
end B126
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span127 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B126
theorem span127 : inspectAll (fun x => sweep A 127 (55+x)) 96 = true := BW.Span.run0 (by decide +kernel)
end B126
end Wits.Gaussian.V14.P1B94.Isolated
end
