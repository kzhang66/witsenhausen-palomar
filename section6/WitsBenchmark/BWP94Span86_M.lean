/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet86_M

@[expose] public section

/-! ### BWP94Span86 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B86
theorem span86 : inspectAll (fun x => sweep A 86 (96+x)) 23 = true := BW.Span.run0 (by decide +kernel)
end B86
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span87 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B86
theorem span87 : inspectAll (fun x => sweep A 87 (95+x)) 24 = true := BW.Span.run0 (by decide +kernel)
end B86
end Wits.Gaussian.V14.P1B94.Isolated
end
