/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.FW3
public import WitsBenchmark.P94Sheet100_M

@[expose] public section

/-! ### P94Sheet104P0_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B104
theorem item0 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(0+x))) (by decide +kernel)
theorem item2 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(2+x))) (by decide +kernel)
theorem item4 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(4+x))) (by decide +kernel)
theorem item6 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(6+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(6+x))) (by decide +kernel)
theorem item8 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(8+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(8+x))) (by decide +kernel)
theorem item10 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(10+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(10+x))) (by decide +kernel)
theorem item12 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(12+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(12+x))) (by decide +kernel)
theorem item14 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(14+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(14+x))) (by decide +kernel)
theorem pay0 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+x)) 16 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 14 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 12 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 10 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 8 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 6 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 0 2 (by rfl) item0) item2) item4) item6) item8) item10) item12) item14)
end B104
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet104P16_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B104
theorem item16 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (16+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (16+(0+x))) (by decide +kernel)
theorem item18 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (16+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (16+(2+x))) (by decide +kernel)
theorem item20 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (16+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (16+(4+x))) (by decide +kernel)
theorem item22 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (16+(6+x))) 2 = true := Fast.bills_of (g := fun x => A.b (16+(6+x))) (by decide +kernel)
theorem item24 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (16+(8+x))) 2 = true := Fast.bills_of (g := fun x => A.b (16+(8+x))) (by decide +kernel)
theorem item26 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (16+(10+x))) 2 = true := Fast.bills_of (g := fun x => A.b (16+(10+x))) (by decide +kernel)
theorem item28 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (16+(12+x))) 2 = true := Fast.bills_of (g := fun x => A.b (16+(12+x))) (by decide +kernel)
theorem item30 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (16+(14+x))) 2 = true := Fast.bills_of (g := fun x => A.b (16+(14+x))) (by decide +kernel)
theorem pay16 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (16+x)) 16 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (16+x)) 14 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (16+x)) 12 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (16+x)) 10 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (16+x)) 8 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (16+x)) 6 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (16+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (16+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (16+x)) 0 2 (by rfl) item16) item18) item20) item22) item24) item26) item28) item30)
end B104
end Wits.Gaussian.V14.P1B94.Isolated
end
