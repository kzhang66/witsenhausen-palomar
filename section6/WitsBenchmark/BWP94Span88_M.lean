/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet86_M

@[expose] public section

/-! ### BWP94Span88 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B88
theorem span88 : inspectAll (fun x => sweep A 88 (94+x)) 26 = true := BW.Span.run0 (by decide +kernel)
end B88
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span89 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B88
theorem span89 : inspectAll (fun x => sweep A 89 (93+x)) 28 = true := BW.Span.run0 (by decide +kernel)
end B88
end Wits.Gaussian.V14.P1B94.Isolated
end
