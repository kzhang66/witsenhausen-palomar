/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet145_M

@[expose] public section

/-! ### BWP94Span147 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B147
theorem span147 : inspectAll (fun x => sweep A 147 (35+x)) 134 = true := BW.Span.run0 (by decide +kernel)
end B147
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span148 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B147
theorem span148 : inspectAll (fun x => sweep A 148 (34+x)) 136 = true := BW.Span.run0 (by decide +kernel)
end B147
end Wits.Gaussian.V14.P1B94.Isolated
end
