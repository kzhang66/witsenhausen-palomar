/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.FW3
public import WitsBenchmark.P94Sheet118

@[expose] public section

/-! ### P94Sheet118P0_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B118
theorem item0 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(0+x))) (by decide +kernel)
theorem item2 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(2+x))) (by decide +kernel)
theorem item4 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (0+(4+x))) (by decide +kernel)
theorem pay0 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (0+x)) 6 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (0+x)) 0 2 (by rfl) item0) item2) item4)
end B118
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet118P6_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B118
theorem item6 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (6+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (6+(0+x))) (by decide +kernel)
theorem item8 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (6+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (6+(2+x))) (by decide +kernel)
theorem item10 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (6+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (6+(4+x))) (by decide +kernel)
theorem pay6 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (6+x)) 6 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (6+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (6+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (6+x)) 0 2 (by rfl) item6) item8) item10)
end B118
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet118P12_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B118
theorem item12 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (12+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (12+(0+x))) (by decide +kernel)
theorem item14 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (12+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (12+(2+x))) (by decide +kernel)
theorem item16 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (12+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (12+(4+x))) (by decide +kernel)
theorem pay12 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (12+x)) 6 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (12+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (12+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (12+x)) 0 2 (by rfl) item12) item14) item16)
end B118
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet118P18_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B118
theorem item18 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (18+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (18+(0+x))) (by decide +kernel)
theorem item20 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (18+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (18+(2+x))) (by decide +kernel)
theorem item22 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (18+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (18+(4+x))) (by decide +kernel)
theorem pay18 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (18+x)) 6 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (18+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (18+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (18+x)) 0 2 (by rfl) item18) item20) item22)
end B118
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet118P24_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B118
theorem item24 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (24+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (24+(0+x))) (by decide +kernel)
theorem item26 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (24+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (24+(2+x))) (by decide +kernel)
theorem item28 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (24+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (24+(4+x))) (by decide +kernel)
theorem pay24 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (24+x)) 6 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (24+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (24+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (24+x)) 0 2 (by rfl) item24) item26) item28)
end B118
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet118P30_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B118
theorem item30 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (30+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (30+(0+x))) (by decide +kernel)
theorem item32 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (30+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (30+(2+x))) (by decide +kernel)
theorem item34 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (30+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (30+(4+x))) (by decide +kernel)
theorem pay30 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (30+x)) 6 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (30+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (30+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (30+x)) 0 2 (by rfl) item30) item32) item34)
end B118
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet118P36_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B118
theorem item36 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (36+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (36+(0+x))) (by decide +kernel)
theorem item38 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (36+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (36+(2+x))) (by decide +kernel)
theorem item40 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (36+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (36+(4+x))) (by decide +kernel)
theorem pay36 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (36+x)) 6 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (36+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (36+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (36+x)) 0 2 (by rfl) item36) item38) item40)
end B118
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet118P42_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B118
theorem item42 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (42+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (42+(0+x))) (by decide +kernel)
theorem item44 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (42+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (42+(2+x))) (by decide +kernel)
theorem item46 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (42+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (42+(4+x))) (by decide +kernel)
theorem pay42 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (42+x)) 6 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (42+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (42+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (42+x)) 0 2 (by rfl) item42) item44) item46)
end B118
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet118P48_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B118
theorem item48 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (48+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (48+(0+x))) (by decide +kernel)
theorem item50 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (48+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (48+(2+x))) (by decide +kernel)
theorem item52 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (48+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (48+(4+x))) (by decide +kernel)
theorem pay48 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (48+x)) 6 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (48+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (48+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (48+x)) 0 2 (by rfl) item48) item50) item52)
end B118
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet118P54_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B118
theorem item54 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (54+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (54+(0+x))) (by decide +kernel)
theorem item56 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (54+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (54+(2+x))) (by decide +kernel)
theorem item58 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (54+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (54+(4+x))) (by decide +kernel)
theorem pay54 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (54+x)) 6 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (54+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (54+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (54+x)) 0 2 (by rfl) item54) item56) item58)
end B118
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet118P60_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B118
theorem item60 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (60+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (60+(0+x))) (by decide +kernel)
theorem item62 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (60+(2+x))) 2 = true := Fast.bills_of (g := fun x => A.b (60+(2+x))) (by decide +kernel)
theorem item64 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (60+(4+x))) 2 = true := Fast.bills_of (g := fun x => A.b (60+(4+x))) (by decide +kernel)
theorem pay60 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (60+x)) 6 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (60+x)) 4 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (60+x)) 2 2 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (60+x)) 0 2 (by rfl) item60) item62) item64)
end B118
end Wits.Gaussian.V14.P1B94.Isolated
end

/-! ### P94Sheet118P78_F -/
section
namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B118
theorem item78 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (78+(0+x))) 2 = true := Fast.bills_of (g := fun x => A.b (78+(0+x))) (by decide +kernel)
theorem item80 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (78+(2+x))) 1 = true := Fast.bills_of (g := fun x => A.b (78+(2+x))) (by decide +kernel)
theorem pay78 : inspectAll (fun x => ((fun h => (A.b h).approved bill)) (78+x)) 3 = true := (join (f:=fun x => ((fun h => (A.b h).approved bill)) (78+x)) 2 1 (join (f:=fun x => ((fun h => (A.b h).approved bill)) (78+x)) 0 2 (by rfl) item78) item80)
end B118
end Wits.Gaussian.V14.P1B94.Isolated
end
