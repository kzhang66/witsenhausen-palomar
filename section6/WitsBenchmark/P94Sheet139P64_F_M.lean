/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.FW3
public import WitsBenchmark.P94Sheet139

@[expose] public section

/-! ### P94Sheet139P64_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item64 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (64+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (64+(0+x))) (by decide +kernel)
theorem item65 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (64+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (64+(1+x))) (by decide +kernel)
theorem item66 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (64+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (64+(2+x))) (by decide +kernel)
theorem item67 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (64+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (64+(3+x))) (by decide +kernel)
theorem pay64 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (64+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (64+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (64+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (64+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (64+x)) 0 1 (by rfl) item64) item65) item66) item67)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P68_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item68 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (68+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (68+(0+x))) (by decide +kernel)
theorem item69 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (68+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (68+(1+x))) (by decide +kernel)
theorem item70 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (68+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (68+(2+x))) (by decide +kernel)
theorem item71 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (68+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (68+(3+x))) (by decide +kernel)
theorem pay68 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (68+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (68+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (68+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (68+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (68+x)) 0 1 (by rfl) item68) item69) item70) item71)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P72_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item72 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (72+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (72+(0+x))) (by decide +kernel)
theorem item73 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (72+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (72+(1+x))) (by decide +kernel)
theorem item74 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (72+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (72+(2+x))) (by decide +kernel)
theorem item75 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (72+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (72+(3+x))) (by decide +kernel)
theorem pay72 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (72+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (72+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (72+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (72+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (72+x)) 0 1 (by rfl) item72) item73) item74) item75)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P76_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item76 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (76+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (76+(0+x))) (by decide +kernel)
theorem item77 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (76+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (76+(1+x))) (by decide +kernel)
theorem item78 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (76+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (76+(2+x))) (by decide +kernel)
theorem item79 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (76+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (76+(3+x))) (by decide +kernel)
theorem pay76 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (76+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (76+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (76+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (76+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (76+x)) 0 1 (by rfl) item76) item77) item78) item79)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P80_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item80 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (80+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (80+(0+x))) (by decide +kernel)
theorem item81 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (80+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (80+(1+x))) (by decide +kernel)
theorem item82 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (80+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (80+(2+x))) (by decide +kernel)
theorem item83 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (80+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (80+(3+x))) (by decide +kernel)
theorem pay80 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (80+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (80+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (80+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (80+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (80+x)) 0 1 (by rfl) item80) item81) item82) item83)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P84_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item84 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (84+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (84+(0+x))) (by decide +kernel)
theorem item85 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (84+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (84+(1+x))) (by decide +kernel)
theorem item86 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (84+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (84+(2+x))) (by decide +kernel)
theorem item87 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (84+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (84+(3+x))) (by decide +kernel)
theorem pay84 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (84+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (84+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (84+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (84+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (84+x)) 0 1 (by rfl) item84) item85) item86) item87)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P88_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item88 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (88+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (88+(0+x))) (by decide +kernel)
theorem item89 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (88+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (88+(1+x))) (by decide +kernel)
theorem item90 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (88+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (88+(2+x))) (by decide +kernel)
theorem item91 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (88+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (88+(3+x))) (by decide +kernel)
theorem pay88 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (88+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (88+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (88+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (88+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (88+x)) 0 1 (by rfl) item88) item89) item90) item91)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P92_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item92 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (92+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (92+(0+x))) (by decide +kernel)
theorem item93 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (92+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (92+(1+x))) (by decide +kernel)
theorem item94 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (92+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (92+(2+x))) (by decide +kernel)
theorem item95 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (92+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (92+(3+x))) (by decide +kernel)
theorem pay92 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (92+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (92+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (92+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (92+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (92+x)) 0 1 (by rfl) item92) item93) item94) item95)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P96_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item96 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (96+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (96+(0+x))) (by decide +kernel)
theorem item97 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (96+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (96+(1+x))) (by decide +kernel)
theorem item98 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (96+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (96+(2+x))) (by decide +kernel)
theorem item99 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (96+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (96+(3+x))) (by decide +kernel)
theorem pay96 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (96+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (96+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (96+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (96+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (96+x)) 0 1 (by rfl) item96) item97) item98) item99)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P100_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item100 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (100+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (100+(0+x))) (by decide +kernel)
theorem item101 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (100+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (100+(1+x))) (by decide +kernel)
theorem item102 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (100+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (100+(2+x))) (by decide +kernel)
theorem item103 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (100+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (100+(3+x))) (by decide +kernel)
theorem pay100 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (100+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (100+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (100+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (100+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (100+x)) 0 1 (by rfl) item100) item101) item102) item103)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P104_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item104 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (104+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (104+(0+x))) (by decide +kernel)
theorem item105 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (104+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (104+(1+x))) (by decide +kernel)
theorem item106 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (104+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (104+(2+x))) (by decide +kernel)
theorem item107 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (104+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (104+(3+x))) (by decide +kernel)
theorem pay104 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (104+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (104+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (104+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (104+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (104+x)) 0 1 (by rfl) item104) item105) item106) item107)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P108_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item108 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (108+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (108+(0+x))) (by decide +kernel)
theorem item109 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (108+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (108+(1+x))) (by decide +kernel)
theorem item110 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (108+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (108+(2+x))) (by decide +kernel)
theorem item111 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (108+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (108+(3+x))) (by decide +kernel)
theorem pay108 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (108+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (108+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (108+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (108+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (108+x)) 0 1 (by rfl) item108) item109) item110) item111)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P112_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item112 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (112+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (112+(0+x))) (by decide +kernel)
theorem item113 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (112+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (112+(1+x))) (by decide +kernel)
theorem item114 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (112+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (112+(2+x))) (by decide +kernel)
theorem item115 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (112+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (112+(3+x))) (by decide +kernel)
theorem pay112 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (112+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (112+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (112+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (112+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (112+x)) 0 1 (by rfl) item112) item113) item114) item115)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P116_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item116 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (116+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (116+(0+x))) (by decide +kernel)
theorem item117 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (116+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (116+(1+x))) (by decide +kernel)
theorem item118 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (116+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (116+(2+x))) (by decide +kernel)
theorem item119 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (116+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (116+(3+x))) (by decide +kernel)
theorem pay116 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (116+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (116+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (116+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (116+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (116+x)) 0 1 (by rfl) item116) item117) item118) item119)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P120_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item120 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (120+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (120+(0+x))) (by decide +kernel)
theorem item121 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (120+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (120+(1+x))) (by decide +kernel)
theorem item122 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (120+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (120+(2+x))) (by decide +kernel)
theorem item123 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (120+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (120+(3+x))) (by decide +kernel)
theorem pay120 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (120+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (120+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (120+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (120+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (120+x)) 0 1 (by rfl) item120) item121) item122) item123)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P124_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item124 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (124+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (124+(0+x))) (by decide +kernel)
theorem item125 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (124+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (124+(1+x))) (by decide +kernel)
theorem item126 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (124+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (124+(2+x))) (by decide +kernel)
theorem item127 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (124+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (124+(3+x))) (by decide +kernel)
theorem pay124 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (124+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (124+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (124+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (124+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (124+x)) 0 1 (by rfl) item124) item125) item126) item127)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end
