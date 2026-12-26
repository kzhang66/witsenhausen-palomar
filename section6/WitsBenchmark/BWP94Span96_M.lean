/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet86_M

@[expose] public section

/-! ### BWP94Span96 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B96
theorem span96 : inspectAll (fun x => sweep A 96 (86+x)) 40 = true := BW.Span.run0 (by decide +kernel)
end B96
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span97 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B96
theorem span97 : inspectAll (fun x => sweep A 97 (85+x)) 42 = true := BW.Span.run0 (by decide +kernel)
end B96
end Wits.Gaussian.V14.P1B94.Isolated
end
