/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet100_M

@[expose] public section

/-! ### BWP94Span102 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B102
theorem span102 : inspectAll (fun x => sweep A 102 (80+x)) 51 = true := BW.Span.run0 (by decide +kernel)
end B102
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span103 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B102
theorem span103 : inspectAll (fun x => sweep A 103 (79+x)) 53 = true := BW.Span.run0 (by decide +kernel)
end B102
end Wits.Gaussian.V14.P1B94.Isolated
end
