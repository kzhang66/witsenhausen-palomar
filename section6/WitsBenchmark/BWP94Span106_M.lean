/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet106_M

@[expose] public section

/-! ### BWP94Span106 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B106
theorem span106 : inspectAll (fun x => sweep A 106 (76+x)) 58 = true := BW.Span.run0 (by decide +kernel)
end B106
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span107 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B106
theorem span107 : inspectAll (fun x => sweep A 107 (75+x)) 60 = true := BW.Span.run0 (by decide +kernel)
end B106
end Wits.Gaussian.V14.P1B94.Isolated
end
