/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.FW3
public import WitsBenchmark.P94Sheet134

@[expose] public section

/-! ### P94Sheet134P128_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B134
theorem item128 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (128+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (128+(0+x))) (by decide +kernel)
theorem item130 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (128+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (128+(2+x))) (by decide +kernel)
theorem pay128 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (128+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (128+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (128+x)) 0 2 (by rfl) item128) item130)
end B134
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet134P132_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B134
theorem item132 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (132+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (132+(0+x))) (by decide +kernel)
theorem item134 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (132+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (132+(2+x))) (by decide +kernel)
theorem pay132 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (132+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (132+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (132+x)) 0 2 (by rfl) item132) item134)
end B134
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet134P136_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B134
theorem item136 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (136+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (136+(0+x))) (by decide +kernel)
theorem item138 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (136+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (136+(2+x))) (by decide +kernel)
theorem pay136 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (136+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (136+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (136+x)) 0 2 (by rfl) item136) item138)
end B134
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet134P140_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B134
theorem item140 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (140+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (140+(0+x))) (by decide +kernel)
theorem item142 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (140+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (140+(2+x))) (by decide +kernel)
theorem pay140 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (140+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (140+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (140+x)) 0 2 (by rfl) item140) item142)
end B134
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet134P144_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B134
theorem item144 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (144+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (144+(0+x))) (by decide +kernel)
theorem pay144 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (144+x)) 2 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (144+x)) 0 2 (by rfl) item144)
end B134
end Wits.Gaussian.V14.P1B94.Isolated
end
