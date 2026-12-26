/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet151_M

@[expose] public section

/-! ### BWP94Span151 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B151
theorem span151 : inspectAll (fun x => sweep A 151 (31+x)) 141 = true := BW.Span.run0 (by decide +kernel)
end B151
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span152 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B151
theorem span152 : inspectAll (fun x => sweep A 152 (30+x)) 143 = true := BW.Span.run0 (by decide +kernel)
end B151
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span153 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B151
theorem span153 : inspectAll (fun x => sweep A 153 (29+x)) 145 = true := BW.Span.run0 (by decide +kernel)
end B151
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span154 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B151
theorem span154 : inspectAll (fun x => sweep A 154 (28+x)) 147 = true := BW.Span.run0 (by decide +kernel)
end B151
end Wits.Gaussian.V14.P1B94.Isolated
end
