/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet86_M

@[expose] public section

/-! ### BWP94Span98 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B98
theorem span98 : inspectAll (fun x => sweep A 98 (84+x)) 44 = true := BW.Span.run0 (by decide +kernel)
end B98
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span99 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B98
theorem span99 : inspectAll (fun x => sweep A 99 (83+x)) 46 = true := BW.Span.run0 (by decide +kernel)
end B98
end Wits.Gaussian.V14.P1B94.Isolated
end
