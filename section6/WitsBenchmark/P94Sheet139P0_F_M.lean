/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.FW3
public import WitsBenchmark.P94Sheet139

@[expose] public section

/-! ### P94Sheet139P0_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item0 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (0+(0+x))) (by decide +kernel)
theorem item1 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (0+(1+x))) (by decide +kernel)
theorem item2 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (0+(2+x))) (by decide +kernel)
theorem item3 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (0+(3+x))) (by decide +kernel)
theorem pay0 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 0 1 (by rfl) item0) item1) item2) item3)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P4_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item4 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (4+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (4+(0+x))) (by decide +kernel)
theorem item5 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (4+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (4+(1+x))) (by decide +kernel)
theorem item6 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (4+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (4+(2+x))) (by decide +kernel)
theorem item7 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (4+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (4+(3+x))) (by decide +kernel)
theorem pay4 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (4+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (4+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (4+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (4+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (4+x)) 0 1 (by rfl) item4) item5) item6) item7)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P8_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item8 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (8+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (8+(0+x))) (by decide +kernel)
theorem item9 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (8+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (8+(1+x))) (by decide +kernel)
theorem item10 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (8+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (8+(2+x))) (by decide +kernel)
theorem item11 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (8+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (8+(3+x))) (by decide +kernel)
theorem pay8 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (8+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (8+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (8+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (8+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (8+x)) 0 1 (by rfl) item8) item9) item10) item11)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P12_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item12 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (12+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (12+(0+x))) (by decide +kernel)
theorem item13 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (12+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (12+(1+x))) (by decide +kernel)
theorem item14 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (12+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (12+(2+x))) (by decide +kernel)
theorem item15 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (12+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (12+(3+x))) (by decide +kernel)
theorem pay12 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (12+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (12+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (12+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (12+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (12+x)) 0 1 (by rfl) item12) item13) item14) item15)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P16_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item16 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (16+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (16+(0+x))) (by decide +kernel)
theorem item17 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (16+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (16+(1+x))) (by decide +kernel)
theorem item18 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (16+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (16+(2+x))) (by decide +kernel)
theorem item19 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (16+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (16+(3+x))) (by decide +kernel)
theorem pay16 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (16+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (16+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (16+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (16+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (16+x)) 0 1 (by rfl) item16) item17) item18) item19)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P20_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item20 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (20+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (20+(0+x))) (by decide +kernel)
theorem item21 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (20+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (20+(1+x))) (by decide +kernel)
theorem item22 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (20+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (20+(2+x))) (by decide +kernel)
theorem item23 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (20+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (20+(3+x))) (by decide +kernel)
theorem pay20 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (20+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (20+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (20+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (20+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (20+x)) 0 1 (by rfl) item20) item21) item22) item23)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P24_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item24 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (24+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (24+(0+x))) (by decide +kernel)
theorem item25 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (24+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (24+(1+x))) (by decide +kernel)
theorem item26 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (24+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (24+(2+x))) (by decide +kernel)
theorem item27 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (24+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (24+(3+x))) (by decide +kernel)
theorem pay24 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (24+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (24+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (24+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (24+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (24+x)) 0 1 (by rfl) item24) item25) item26) item27)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P28_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item28 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (28+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (28+(0+x))) (by decide +kernel)
theorem item29 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (28+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (28+(1+x))) (by decide +kernel)
theorem item30 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (28+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (28+(2+x))) (by decide +kernel)
theorem item31 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (28+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (28+(3+x))) (by decide +kernel)
theorem pay28 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (28+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (28+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (28+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (28+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (28+x)) 0 1 (by rfl) item28) item29) item30) item31)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P32_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item32 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (32+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (32+(0+x))) (by decide +kernel)
theorem item33 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (32+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (32+(1+x))) (by decide +kernel)
theorem item34 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (32+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (32+(2+x))) (by decide +kernel)
theorem item35 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (32+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (32+(3+x))) (by decide +kernel)
theorem pay32 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (32+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (32+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (32+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (32+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (32+x)) 0 1 (by rfl) item32) item33) item34) item35)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P36_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item36 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (36+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (36+(0+x))) (by decide +kernel)
theorem item37 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (36+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (36+(1+x))) (by decide +kernel)
theorem item38 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (36+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (36+(2+x))) (by decide +kernel)
theorem item39 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (36+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (36+(3+x))) (by decide +kernel)
theorem pay36 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (36+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (36+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (36+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (36+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (36+x)) 0 1 (by rfl) item36) item37) item38) item39)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P40_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item40 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (40+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (40+(0+x))) (by decide +kernel)
theorem item41 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (40+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (40+(1+x))) (by decide +kernel)
theorem item42 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (40+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (40+(2+x))) (by decide +kernel)
theorem item43 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (40+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (40+(3+x))) (by decide +kernel)
theorem pay40 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (40+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (40+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (40+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (40+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (40+x)) 0 1 (by rfl) item40) item41) item42) item43)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P44_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item44 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (44+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (44+(0+x))) (by decide +kernel)
theorem item45 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (44+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (44+(1+x))) (by decide +kernel)
theorem item46 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (44+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (44+(2+x))) (by decide +kernel)
theorem item47 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (44+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (44+(3+x))) (by decide +kernel)
theorem pay44 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (44+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (44+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (44+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (44+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (44+x)) 0 1 (by rfl) item44) item45) item46) item47)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P48_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item48 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (48+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (48+(0+x))) (by decide +kernel)
theorem item49 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (48+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (48+(1+x))) (by decide +kernel)
theorem item50 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (48+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (48+(2+x))) (by decide +kernel)
theorem item51 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (48+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (48+(3+x))) (by decide +kernel)
theorem pay48 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (48+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (48+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (48+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (48+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (48+x)) 0 1 (by rfl) item48) item49) item50) item51)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P52_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item52 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (52+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (52+(0+x))) (by decide +kernel)
theorem item53 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (52+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (52+(1+x))) (by decide +kernel)
theorem item54 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (52+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (52+(2+x))) (by decide +kernel)
theorem item55 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (52+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (52+(3+x))) (by decide +kernel)
theorem pay52 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (52+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (52+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (52+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (52+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (52+x)) 0 1 (by rfl) item52) item53) item54) item55)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P56_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item56 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (56+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (56+(0+x))) (by decide +kernel)
theorem item57 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (56+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (56+(1+x))) (by decide +kernel)
theorem item58 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (56+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (56+(2+x))) (by decide +kernel)
theorem item59 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (56+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (56+(3+x))) (by decide +kernel)
theorem pay56 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (56+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (56+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (56+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (56+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (56+x)) 0 1 (by rfl) item56) item57) item58) item59)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet139P60_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
theorem item60 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (60+(0+x))) 1 = true := Fast.bills_of (g := fun x => A.b (60+(0+x))) (by decide +kernel)
theorem item61 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (60+(1+x))) 1 = true := Fast.bills_of (g := fun x => A.b (60+(1+x))) (by decide +kernel)
theorem item62 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (60+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (60+(2+x))) (by decide +kernel)
theorem item63 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (60+(3+x))) 1 = true := Fast.bills_of (g := fun x => A.b (60+(3+x))) (by decide +kernel)
theorem pay60 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (60+x)) 4 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (60+x)) 3 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (60+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (60+x)) 1 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (60+x)) 0 1 (by rfl) item60) item61) item62) item63)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
end
