/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.FW3
public import WitsBenchmark.P94Sheet120

@[expose] public section

/-! ### P94Sheet120P64_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B120
theorem item64 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (64+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (64+(0+x))) (by decide +kernel)
theorem item66 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (64+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (64+(2+x))) (by decide +kernel)
theorem pay64 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (64+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (64+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (64+x)) 0 2 (by rfl) item64) item66)
end B120
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet120P68_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B120
theorem item68 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (68+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (68+(0+x))) (by decide +kernel)
theorem item70 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (68+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (68+(2+x))) (by decide +kernel)
theorem pay68 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (68+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (68+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (68+x)) 0 2 (by rfl) item68) item70)
end B120
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet120P72_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B120
theorem item72 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (72+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (72+(0+x))) (by decide +kernel)
theorem item74 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (72+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (72+(2+x))) (by decide +kernel)
theorem pay72 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (72+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (72+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (72+x)) 0 2 (by rfl) item72) item74)
end B120
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet120P80_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B120
theorem item80 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (80+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (80+(0+x))) (by decide +kernel)
theorem item82 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (80+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (80+(2+x))) (by decide +kernel)
theorem pay80 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (80+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (80+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (80+x)) 0 2 (by rfl) item80) item82)
end B120
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet120P84_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B120
theorem item84 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (84+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (84+(0+x))) (by decide +kernel)
theorem item86 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (84+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (84+(2+x))) (by decide +kernel)
theorem pay84 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (84+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (84+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (84+x)) 0 2 (by rfl) item84) item86)
end B120
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet120P88_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B120
theorem item88 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (88+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (88+(0+x))) (by decide +kernel)
theorem item90 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (88+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (88+(2+x))) (by decide +kernel)
theorem pay88 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (88+x)) 3 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (88+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (88+x)) 0 2 (by rfl) item88) item90)
end B120
end Wits.Gaussian.V14.P1B94.Isolated
end
