/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.FW3
public import WitsBenchmark.P94Sheet86_M

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B92
theorem item0 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(0+x))) (by decide +kernel)
theorem item2 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(2+x))) (by decide +kernel)
theorem item4 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(4+x))) (by decide +kernel)
theorem item6 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(6+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(6+x))) (by decide +kernel)
theorem pay0 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+x)) 8 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 6 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 0 2 (by rfl) item0) item2) item4) item6)
end B92
end Wits.Gaussian.V14.P1B94.Isolated
