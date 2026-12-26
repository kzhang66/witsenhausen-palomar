/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet145_M

@[expose] public section

/-! ### BWP94Span145 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B145
theorem span145 : inspectAll (fun x => sweep A 145 (37+x)) 130 = true := BW.Span.run0 (by decide +kernel)
end B145
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span146 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B145
theorem span146 : inspectAll (fun x => sweep A 146 (36+x)) 132 = true := BW.Span.run0 (by decide +kernel)
end B145
end Wits.Gaussian.V14.P1B94.Isolated
end
