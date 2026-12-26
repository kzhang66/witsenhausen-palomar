/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BP94_M
public import WitsBenchmark.P94Sheet124

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B124
theorem item96 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (96+(0+x))) 2 = true := Fast.bills_all (g := fun x => A.b (96+(0+x))) (by decide +kernel)
theorem item98 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (96+(2+x))) 2 = true := Fast.bills_all (g := fun x => A.b (96+(2+x))) (by decide +kernel)
theorem pay96 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (96+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (96+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (96+x)) 0 2 (by rfl) item96) item98)
end B124
end Wits.Gaussian.V14.P1B94.Isolated
