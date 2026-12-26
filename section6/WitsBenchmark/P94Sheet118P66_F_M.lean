/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BP94_M
public import WitsBenchmark.P94Sheet118

@[expose] public section

/-! ### P94Sheet118P66_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B118
theorem item66 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (66+(0+x))) 2 = true := Fast.bills_all (g := fun x => A.b (66+(0+x))) (by decide +kernel)
theorem item68 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (66+(2+x))) 2 = true := Fast.bills_all (g := fun x => A.b (66+(2+x))) (by decide +kernel)
theorem item70 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (66+(4+x))) 2 = true := Fast.bills_all (g := fun x => A.b (66+(4+x))) (by decide +kernel)
theorem pay66 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (66+x)) 6 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (66+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (66+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (66+x)) 0 2 (by rfl) item66) item68) item70)
end B118
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet118P72_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B118
theorem item72 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (72+(0+x))) 2 = true := Fast.bills_all (g := fun x => A.b (72+(0+x))) (by decide +kernel)
theorem item74 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (72+(2+x))) 2 = true := Fast.bills_all (g := fun x => A.b (72+(2+x))) (by decide +kernel)
theorem item76 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (72+(4+x))) 2 = true := Fast.bills_all (g := fun x => A.b (72+(4+x))) (by decide +kernel)
theorem pay72 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (72+x)) 6 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (72+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (72+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (72+x)) 0 2 (by rfl) item72) item74) item76)
end B118
end Wits.Gaussian.V14.P1B94.Isolated
end
