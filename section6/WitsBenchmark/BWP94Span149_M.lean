/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet145_M

@[expose] public section

/-! ### BWP94Span149 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B149
theorem span149 : inspectAll (fun x => sweep A 149 (33+x)) 138 = true := BW.Span.run0 (by decide +kernel)
end B149
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span150 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B149
theorem span150 : inspectAll (fun x => sweep A 150 (32+x)) 139 = true := BW.Span.run0 (by decide +kernel)
end B149
end Wits.Gaussian.V14.P1B94.Isolated
end
