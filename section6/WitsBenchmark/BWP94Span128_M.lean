/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet128

@[expose] public section

/-! ### BWP94Span128 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B128
theorem span128 : inspectAll (fun x => sweep A 128 (54+x)) 98 = true := BW.Span.run0 (by decide +kernel)
end B128
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span129 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B128
theorem span129 : inspectAll (fun x => sweep A 129 (53+x)) 100 = true := BW.Span.run0 (by decide +kernel)
end B128
end Wits.Gaussian.V14.P1B94.Isolated
end
