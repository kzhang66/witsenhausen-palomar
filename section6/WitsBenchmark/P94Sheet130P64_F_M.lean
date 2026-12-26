/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.FW3
public import WitsBenchmark.P94Sheet130

@[expose] public section

/-! ### P94Sheet130P64_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item64 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (64+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (64+(0+x))) (by decide +kernel)
theorem item66 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (64+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (64+(2+x))) (by decide +kernel)
theorem pay64 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (64+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (64+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (64+x)) 0 2 (by rfl) item64) item66)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P68_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item68 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (68+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (68+(0+x))) (by decide +kernel)
theorem item70 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (68+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (68+(2+x))) (by decide +kernel)
theorem pay68 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (68+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (68+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (68+x)) 0 2 (by rfl) item68) item70)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P72_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item72 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (72+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (72+(0+x))) (by decide +kernel)
theorem item74 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (72+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (72+(2+x))) (by decide +kernel)
theorem pay72 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (72+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (72+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (72+x)) 0 2 (by rfl) item72) item74)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P76_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item76 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (76+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (76+(0+x))) (by decide +kernel)
theorem item78 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (76+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (76+(2+x))) (by decide +kernel)
theorem pay76 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (76+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (76+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (76+x)) 0 2 (by rfl) item76) item78)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P80_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item80 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (80+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (80+(0+x))) (by decide +kernel)
theorem item82 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (80+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (80+(2+x))) (by decide +kernel)
theorem pay80 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (80+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (80+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (80+x)) 0 2 (by rfl) item80) item82)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P84_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item84 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (84+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (84+(0+x))) (by decide +kernel)
theorem item86 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (84+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (84+(2+x))) (by decide +kernel)
theorem pay84 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (84+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (84+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (84+x)) 0 2 (by rfl) item84) item86)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P88_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item88 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (88+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (88+(0+x))) (by decide +kernel)
theorem item90 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (88+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (88+(2+x))) (by decide +kernel)
theorem pay88 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (88+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (88+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (88+x)) 0 2 (by rfl) item88) item90)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P92_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item92 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (92+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (92+(0+x))) (by decide +kernel)
theorem item94 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (92+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (92+(2+x))) (by decide +kernel)
theorem pay92 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (92+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (92+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (92+x)) 0 2 (by rfl) item92) item94)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P96_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item96 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (96+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (96+(0+x))) (by decide +kernel)
theorem item98 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (96+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (96+(2+x))) (by decide +kernel)
theorem pay96 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (96+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (96+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (96+x)) 0 2 (by rfl) item96) item98)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P100_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item100 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (100+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (100+(0+x))) (by decide +kernel)
theorem item102 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (100+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (100+(2+x))) (by decide +kernel)
theorem pay100 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (100+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (100+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (100+x)) 0 2 (by rfl) item100) item102)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P104_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item104 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (104+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (104+(0+x))) (by decide +kernel)
theorem item106 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (104+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (104+(2+x))) (by decide +kernel)
theorem pay104 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (104+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (104+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (104+x)) 0 2 (by rfl) item104) item106)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P108_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item108 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (108+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (108+(0+x))) (by decide +kernel)
theorem item110 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (108+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (108+(2+x))) (by decide +kernel)
theorem pay108 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (108+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (108+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (108+x)) 0 2 (by rfl) item108) item110)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P112_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item112 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (112+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (112+(0+x))) (by decide +kernel)
theorem item114 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (112+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (112+(2+x))) (by decide +kernel)
theorem pay112 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (112+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (112+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (112+x)) 0 2 (by rfl) item112) item114)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P116_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item116 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (116+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (116+(0+x))) (by decide +kernel)
theorem item118 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (116+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (116+(2+x))) (by decide +kernel)
theorem pay116 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (116+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (116+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (116+x)) 0 2 (by rfl) item116) item118)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P120_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item120 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (120+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (120+(0+x))) (by decide +kernel)
theorem item122 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (120+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (120+(2+x))) (by decide +kernel)
theorem pay120 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (120+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (120+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (120+x)) 0 2 (by rfl) item120) item122)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet130P124_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B130
theorem item124 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (124+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (124+(0+x))) (by decide +kernel)
theorem item126 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (124+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (124+(2+x))) (by decide +kernel)
theorem pay124 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (124+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (124+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (124+x)) 0 2 (by rfl) item124) item126)
end B130
end Wits.Gaussian.V14.P1B94.Isolated
end
