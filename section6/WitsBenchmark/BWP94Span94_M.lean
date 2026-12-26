/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet86_M

@[expose] public section

/-! ### BWP94Span94 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B94
theorem span94 : inspectAll (fun x => sweep A 94 (88+x)) 37 = true := BW.Span.run0 (by decide +kernel)
end B94
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span95 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B94
theorem span95 : inspectAll (fun x => sweep A 95 (87+x)) 38 = true := BW.Span.run0 (by decide +kernel)
end B94
end Wits.Gaussian.V14.P1B94.Isolated
end
