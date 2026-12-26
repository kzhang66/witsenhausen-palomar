/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet100_M

@[expose] public section

/-! ### BWP94Span104 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B104
theorem span104 : inspectAll (fun x => sweep A 104 (78+x)) 55 = true := BW.Span.run0 (by decide +kernel)
end B104
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span105 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B104
theorem span105 : inspectAll (fun x => sweep A 105 (77+x)) 56 = true := BW.Span.run0 (by decide +kernel)
end B104
end Wits.Gaussian.V14.P1B94.Isolated
end
