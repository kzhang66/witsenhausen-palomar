/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWSpan
public import WitsBenchmark.P94Sheet151_M

@[expose] public section

/-! ### BWP94Span162 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B162
theorem span162 : inspectAll (fun x => sweep A 162 (20+x)) 162 = true := BW.Span.run0 (by decide +kernel)
end B162
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span163 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B162
theorem span163 : inspectAll (fun x => sweep A 163 (19+x)) 164 = true := BW.Span.run0 (by decide +kernel)
end B162
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span164 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B162
theorem span164 : inspectAll (fun x => sweep A 164 (18+x)) 166 = true := BW.Span.run0 (by decide +kernel)
end B162
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span165 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B162
theorem span165 : inspectAll (fun x => sweep A 165 (17+x)) 168 = true := BW.Span.run0 (by decide +kernel)
end B162
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### BWP94Span166 -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B162
theorem span166 : inspectAll (fun x => sweep A 166 (16+x)) 170 = true := BW.Span.run0 (by decide +kernel)
end B162
end Wits.Gaussian.V14.P1B94.Isolated
end
