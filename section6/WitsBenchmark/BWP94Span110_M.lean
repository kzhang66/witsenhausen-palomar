/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet110_M

@[expose] public section

/-! ### BWP94Span110 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B110
theorem span110 : inspectAll (fun x => sweep A 110 (72+x)) 65 = true := BW.Span.run0 (by decide +kernel)
end B110
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span111 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B110
theorem span111 : inspectAll (fun x => sweep A 111 (71+x)) 67 = true := BW.Span.run0 (by decide +kernel)
end B110
end Wits.Gaussian.V14.P1B94.Isolated
end
