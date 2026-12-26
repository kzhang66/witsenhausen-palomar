/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.FW3
public import WitsBenchmark.P94Sheet139

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item128 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (128+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (128+(0+x))) (by decide +kernel)
theorem item129 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (128+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (128+(1+x))) (by decide +kernel)
theorem item130 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (128+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (128+(2+x))) (by decide +kernel)
theorem item131 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (128+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (128+(3+x))) (by decide +kernel)
theorem pay128 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (128+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (128+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (128+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (128+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (128+x)) 0 1 (by rfl) item128) item129) item130) item131)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
