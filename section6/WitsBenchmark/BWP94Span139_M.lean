/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet139

@[expose] public section

/-! ### BWP94Span139 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem span139 : inspectAll (fun x => sweep A 139 (43+x)) 119 = true := BW.Span.run0 (by decide +kernel)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span140 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem span140 : inspectAll (fun x => sweep A 140 (42+x)) 121 = true := BW.Span.run0 (by decide +kernel)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span141 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem span141 : inspectAll (fun x => sweep A 141 (41+x)) 122 = true := BW.Span.run0 (by decide +kernel)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end
