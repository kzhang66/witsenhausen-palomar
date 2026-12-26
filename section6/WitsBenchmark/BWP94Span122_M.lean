/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet122

@[expose] public section

/-! ### BWP94Span122 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B122
theorem span122 : inspectAll (fun x => sweep A 122 (60+x)) 87 = true := BW.Span.run0 (by decide +kernel)
end B122
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span123 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B122
theorem span123 : inspectAll (fun x => sweep A 123 (59+x)) 89 = true := BW.Span.run0 (by decide +kernel)
end B122
end Wits.Gaussian.V14.P1B94.Isolated
end
