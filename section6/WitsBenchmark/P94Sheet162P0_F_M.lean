/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.FW3
public import WitsBenchmark.P94Sheet151_M

@[expose] public section

/-! ### P94Sheet162P0_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B162
theorem item0 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(0+x))) (by decide +kernel)
theorem item2 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(2+x))) (by decide +kernel)
theorem pay0 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 0 2 (by rfl) item0) item2)
end B162
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet162P4_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B162
theorem item4 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (4+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (4+(0+x))) (by decide +kernel)
theorem item6 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (4+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (4+(2+x))) (by decide +kernel)
theorem pay4 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (4+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (4+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (4+x)) 0 2 (by rfl) item4) item6)
end B162
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet162P8_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B162
theorem item8 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (8+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (8+(0+x))) (by decide +kernel)
theorem item10 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (8+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (8+(2+x))) (by decide +kernel)
theorem pay8 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (8+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (8+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (8+x)) 0 2 (by rfl) item8) item10)
end B162
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet162P12_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B162
theorem item12 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (12+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (12+(0+x))) (by decide +kernel)
theorem item14 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (12+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (12+(2+x))) (by decide +kernel)
theorem pay12 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (12+x)) 3 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (12+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (12+x)) 0 2 (by rfl) item12) item14)
end B162
end Wits.Gaussian.V14.P1B94.Isolated
end
