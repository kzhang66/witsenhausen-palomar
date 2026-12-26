/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.FW3
public import WitsBenchmark.P94Sheet142

@[expose] public section

/-! ### P94Sheet142P64_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B142
theorem item64 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (64+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (64+(0+x))) (by decide +kernel)
theorem item66 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (64+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (64+(2+x))) (by decide +kernel)
theorem pay64 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (64+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (64+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (64+x)) 0 2 (by rfl) item64) item66)
end B142
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet142P68_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B142
theorem item68 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (68+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (68+(0+x))) (by decide +kernel)
theorem item70 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (68+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (68+(2+x))) (by decide +kernel)
theorem pay68 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (68+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (68+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (68+x)) 0 2 (by rfl) item68) item70)
end B142
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet142P72_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B142
theorem item72 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (72+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (72+(0+x))) (by decide +kernel)
theorem item74 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (72+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (72+(2+x))) (by decide +kernel)
theorem pay72 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (72+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (72+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (72+x)) 0 2 (by rfl) item72) item74)
end B142
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet142P76_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B142
theorem item76 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (76+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (76+(0+x))) (by decide +kernel)
theorem item78 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (76+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (76+(2+x))) (by decide +kernel)
theorem pay76 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (76+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (76+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (76+x)) 0 2 (by rfl) item76) item78)
end B142
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet142P80_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B142
theorem item80 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (80+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (80+(0+x))) (by decide +kernel)
theorem pay80 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (80+x)) 1 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (80+x)) 0 1 (by rfl) item80)
end B142
end Wits.Gaussian.V14.P1B94.Isolated
end
