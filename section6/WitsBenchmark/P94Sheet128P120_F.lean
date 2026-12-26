/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BP94_M
public import WitsBenchmark.P94Sheet128

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B128
theorem item120 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (120+(0+x))) 2 = true := Fast.bills_all (g := fun x => A.b (120+(0+x))) (by decide +kernel)
theorem item122 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (120+(2+x))) 2 = true := Fast.bills_all (g := fun x => A.b (120+(2+x))) (by decide +kernel)
theorem pay120 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (120+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (120+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (120+x)) 0 2 (by rfl) item120) item122)
end B128
end Wits.Gaussian.V14.P1B94.Isolated
