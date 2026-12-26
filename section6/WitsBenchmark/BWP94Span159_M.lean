/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet151_M

@[expose] public section

/-! ### BWP94Span159 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B159
theorem span159 : inspectAll (fun x => sweep A 159 (23+x)) 156 = true := BW.Span.run0 (by decide +kernel)
end B159
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span160 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B159
theorem span160 : inspectAll (fun x => sweep A 160 (22+x)) 158 = true := BW.Span.run0 (by decide +kernel)
end B159
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span161 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B159
theorem span161 : inspectAll (fun x => sweep A 161 (21+x)) 160 = true := BW.Span.run0 (by decide +kernel)
end B159
end Wits.Gaussian.V14.P1B94.Isolated
end
