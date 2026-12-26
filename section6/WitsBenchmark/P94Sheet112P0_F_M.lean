/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.FW3
public import WitsBenchmark.P94Sheet110_M

@[expose] public section

/-! ### P94Sheet112P0_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B112
theorem item0 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(0+x))) (by decide +kernel)
theorem item2 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(2+x))) (by decide +kernel)
theorem item4 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(4+x))) (by decide +kernel)
theorem pay0 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+x)) 6 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 0 2 (by rfl) item0) item2) item4)
end B112
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet112P6_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B112
theorem item6 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (6+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (6+(0+x))) (by decide +kernel)
theorem item8 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (6+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (6+(2+x))) (by decide +kernel)
theorem item10 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (6+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (6+(4+x))) (by decide +kernel)
theorem pay6 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (6+x)) 6 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (6+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (6+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (6+x)) 0 2 (by rfl) item6) item8) item10)
end B112
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet112P12_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B112
theorem item12 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (12+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (12+(0+x))) (by decide +kernel)
theorem item14 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (12+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (12+(2+x))) (by decide +kernel)
theorem item16 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (12+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (12+(4+x))) (by decide +kernel)
theorem pay12 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (12+x)) 6 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (12+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (12+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (12+x)) 0 2 (by rfl) item12) item14) item16)
end B112
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet112P18_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B112
theorem item18 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (18+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (18+(0+x))) (by decide +kernel)
theorem item20 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (18+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (18+(2+x))) (by decide +kernel)
theorem item22 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (18+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (18+(4+x))) (by decide +kernel)
theorem pay18 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (18+x)) 6 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (18+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (18+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (18+x)) 0 2 (by rfl) item18) item20) item22)
end B112
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet112P24_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B112
theorem item24 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (24+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (24+(0+x))) (by decide +kernel)
theorem item26 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (24+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (24+(2+x))) (by decide +kernel)
theorem item28 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (24+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (24+(4+x))) (by decide +kernel)
theorem pay24 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (24+x)) 6 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (24+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (24+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (24+x)) 0 2 (by rfl) item24) item26) item28)
end B112
end Wits.Gaussian.V14.P1B94.Isolated
end
