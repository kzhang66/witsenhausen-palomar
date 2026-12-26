/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.FW3
public import WitsBenchmark.P94Sheet130

@[expose] public section

/-! ### P94Sheet130P128_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item128 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (128+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (128+(0+x))) (by decide +kernel)
theorem item130 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (128+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (128+(2+x))) (by decide +kernel)
theorem pay128 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (128+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (128+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (128+x)) 0 2 (by rfl) item128) item130)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P132_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item132 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (132+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (132+(0+x))) (by decide +kernel)
theorem item134 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (132+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (132+(2+x))) (by decide +kernel)
theorem pay132 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (132+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (132+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (132+x)) 0 2 (by rfl) item132) item134)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P136_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item136 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (136+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (136+(0+x))) (by decide +kernel)
theorem item138 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (136+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (136+(2+x))) (by decide +kernel)
theorem pay136 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (136+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (136+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (136+x)) 0 2 (by rfl) item136) item138)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P140_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item140 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (140+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (140+(0+x))) (by decide +kernel)
theorem item142 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (140+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (140+(2+x))) (by decide +kernel)
theorem pay140 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (140+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (140+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (140+x)) 0 2 (by rfl) item140) item142)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P144_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item144 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (144+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (144+(0+x))) (by decide +kernel)
theorem item146 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (144+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (144+(2+x))) (by decide +kernel)
theorem pay144 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (144+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (144+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (144+x)) 0 2 (by rfl) item144) item146)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P148_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item148 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (148+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (148+(0+x))) (by decide +kernel)
theorem item150 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (148+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (148+(2+x))) (by decide +kernel)
theorem pay148 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (148+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (148+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (148+x)) 0 2 (by rfl) item148) item150)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P152_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item152 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (152+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (152+(0+x))) (by decide +kernel)
theorem item154 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (152+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (152+(2+x))) (by decide +kernel)
theorem pay152 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (152+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (152+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (152+x)) 0 2 (by rfl) item152) item154)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P156_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item156 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (156+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (156+(0+x))) (by decide +kernel)
theorem item158 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (156+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (156+(2+x))) (by decide +kernel)
theorem pay156 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (156+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (156+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (156+x)) 0 2 (by rfl) item156) item158)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P160_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item160 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (160+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (160+(0+x))) (by decide +kernel)
theorem item162 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (160+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (160+(2+x))) (by decide +kernel)
theorem pay160 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (160+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (160+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (160+x)) 0 2 (by rfl) item160) item162)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P164_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item164 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (164+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (164+(0+x))) (by decide +kernel)
theorem item166 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (164+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (164+(2+x))) (by decide +kernel)
theorem pay164 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (164+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (164+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (164+x)) 0 2 (by rfl) item164) item166)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P168_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item168 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (168+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (168+(0+x))) (by decide +kernel)
theorem item170 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (168+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (168+(2+x))) (by decide +kernel)
theorem pay168 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (168+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (168+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (168+x)) 0 2 (by rfl) item168) item170)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end
