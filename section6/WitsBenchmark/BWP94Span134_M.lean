/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet134

@[expose] public section

/-! ### BWP94Span134 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B134
theorem span134 : inspectAll (fun x => sweep A 134 (48+x)) 109 = true := BW.Span.run0 (by decide +kernel)
end B134
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span135 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B134
theorem span135 : inspectAll (fun x => sweep A 135 (47+x)) 111 = true := BW.Span.run0 (by decide +kernel)
end B134
end Wits.Gaussian.V14.P1B94.Isolated
end
