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
theorem lockedScan0 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (0+x)) 32 = true := Fast.tickets_of (g := fun x => 0+x) (by decide +kernel)
theorem lockedScan32 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (32+x)) 32 = true := Fast.tickets_of (g := fun x => 32+x) (by decide +kernel)
theorem lockedScan64 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (64+x)) 32 = true := Fast.tickets_of (g := fun x => 64+x) (by decide +kernel)
theorem lockedScan96 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (96+x)) 32 = true := Fast.tickets_of (g := fun x => 96+x) (by decide +kernel)
theorem lockedScan128 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (128+x)) 32 = true := Fast.tickets_of (g := fun x => 128+x) (by decide +kernel)
theorem lockedScan160 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (160+x)) 32 = true := Fast.tickets_of (g := fun x => 160+x) (by decide +kernel)
theorem lockedScan192 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (192+x)) 32 = true := Fast.tickets_of (g := fun x => 192+x) (by decide +kernel)
theorem lockedScan224 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (224+x)) 32 = true := Fast.tickets_of (g := fun x => 224+x) (by decide +kernel)
theorem lockedScan256 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (256+x)) 32 = true := Fast.tickets_of (g := fun x => 256+x) (by decide +kernel)
theorem lockedScan288 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (288+x)) 32 = true := Fast.tickets_of (g := fun x => 288+x) (by decide +kernel)
theorem lockedScan320 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (320+x)) 32 = true := Fast.tickets_of (g := fun x => 320+x) (by decide +kernel)
theorem lockedScan352 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (352+x)) 32 = true := Fast.tickets_of (g := fun x => 352+x) (by decide +kernel)
theorem lockedScan384 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (384+x)) 32 = true := Fast.tickets_of (g := fun x => 384+x) (by decide +kernel)
theorem lockedScan416 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (416+x)) 32 = true := Fast.tickets_of (g := fun x => 416+x) (by decide +kernel)
theorem lockedScan448 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (448+x)) 21 = true := Fast.tickets_of (g := fun x => 448+x) (by decide +kernel)
theorem lockedScan : inspectAll (fun h => ticketOK (ticket A.W A.tokens h)) A.tokens = true := (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 448 21 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 416 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 384 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 352 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 320 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 288 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 256 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 224 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 192 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 160 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 128 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 96 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 64 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 32 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 0 32 (by rfl) lockedScan0) lockedScan32) lockedScan64) lockedScan96) lockedScan128) lockedScan160) lockedScan192) lockedScan224) lockedScan256) lockedScan288) lockedScan320) lockedScan352) lockedScan384) lockedScan416) lockedScan448)
theorem locked : A.locked = true := by
  rw [Book.locked,lockedScan]
  decide +kernel
theorem routes0 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (0+x)) 4 = true := Fast.routes_of (g := fun x => A.r (0+x)) (by decide +kernel)
theorem routes4 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (4+x)) 4 = true := Fast.routes_of (g := fun x => A.r (4+x)) (by decide +kernel)
theorem routes8 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (8+x)) 4 = true := Fast.routes_of (g := fun x => A.r (8+x)) (by decide +kernel)
theorem routes12 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (12+x)) 4 = true := Fast.routes_of (g := fun x => A.r (12+x)) (by decide +kernel)
theorem routes16 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (16+x)) 4 = true := Fast.routes_of (g := fun x => A.r (16+x)) (by decide +kernel)
theorem routes20 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (20+x)) 4 = true := Fast.routes_of (g := fun x => A.r (20+x)) (by decide +kernel)
theorem routes24 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (24+x)) 4 = true := Fast.routes_of (g := fun x => A.r (24+x)) (by decide +kernel)
theorem routes28 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (28+x)) 4 = true := Fast.routes_of (g := fun x => A.r (28+x)) (by decide +kernel)
theorem routes32 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (32+x)) 4 = true := Fast.routes_of (g := fun x => A.r (32+x)) (by decide +kernel)
theorem routes36 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (36+x)) 4 = true := Fast.routes_of (g := fun x => A.r (36+x)) (by decide +kernel)
theorem routes40 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (40+x)) 4 = true := Fast.routes_of (g := fun x => A.r (40+x)) (by decide +kernel)
theorem routes44 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (44+x)) 4 = true := Fast.routes_of (g := fun x => A.r (44+x)) (by decide +kernel)
theorem routes48 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (48+x)) 4 = true := Fast.routes_of (g := fun x => A.r (48+x)) (by decide +kernel)
theorem routes52 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (52+x)) 4 = true := Fast.routes_of (g := fun x => A.r (52+x)) (by decide +kernel)
theorem routes56 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (56+x)) 4 = true := Fast.routes_of (g := fun x => A.r (56+x)) (by decide +kernel)
theorem routes60 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (60+x)) 4 = true := Fast.routes_of (g := fun x => A.r (60+x)) (by decide +kernel)
theorem routes64 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (64+x)) 4 = true := Fast.routes_of (g := fun x => A.r (64+x)) (by decide +kernel)
theorem routes68 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (68+x)) 4 = true := Fast.routes_of (g := fun x => A.r (68+x)) (by decide +kernel)
theorem routes72 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (72+x)) 4 = true := Fast.routes_of (g := fun x => A.r (72+x)) (by decide +kernel)
theorem routes76 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (76+x)) 4 = true := Fast.routes_of (g := fun x => A.r (76+x)) (by decide +kernel)
theorem routes80 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (80+x)) 4 = true := Fast.routes_of (g := fun x => A.r (80+x)) (by decide +kernel)
theorem routes84 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (84+x)) 4 = true := Fast.routes_of (g := fun x => A.r (84+x)) (by decide +kernel)
theorem routes88 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (88+x)) 4 = true := Fast.routes_of (g := fun x => A.r (88+x)) (by decide +kernel)
theorem routes92 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (92+x)) 4 = true := Fast.routes_of (g := fun x => A.r (92+x)) (by decide +kernel)
theorem routes96 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (96+x)) 4 = true := Fast.routes_of (g := fun x => A.r (96+x)) (by decide +kernel)
theorem routes100 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (100+x)) 4 = true := Fast.routes_of (g := fun x => A.r (100+x)) (by decide +kernel)
theorem routes104 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (104+x)) 4 = true := Fast.routes_of (g := fun x => A.r (104+x)) (by decide +kernel)
theorem routes108 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (108+x)) 4 = true := Fast.routes_of (g := fun x => A.r (108+x)) (by decide +kernel)
theorem routes112 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (112+x)) 4 = true := Fast.routes_of (g := fun x => A.r (112+x)) (by decide +kernel)
theorem routes116 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (116+x)) 4 = true := Fast.routes_of (g := fun x => A.r (116+x)) (by decide +kernel)
theorem routes120 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (120+x)) 4 = true := Fast.routes_of (g := fun x => A.r (120+x)) (by decide +kernel)
theorem routes124 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (124+x)) 4 = true := Fast.routes_of (g := fun x => A.r (124+x)) (by decide +kernel)
theorem routes128 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (128+x)) 4 = true := Fast.routes_of (g := fun x => A.r (128+x)) (by decide +kernel)
theorem routes132 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (132+x)) 4 = true := Fast.routes_of (g := fun x => A.r (132+x)) (by decide +kernel)
theorem routes136 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (136+x)) 4 = true := Fast.routes_of (g := fun x => A.r (136+x)) (by decide +kernel)
theorem routes140 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (140+x)) 4 = true := Fast.routes_of (g := fun x => A.r (140+x)) (by decide +kernel)
theorem routes144 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (144+x)) 4 = true := Fast.routes_of (g := fun x => A.r (144+x)) (by decide +kernel)
theorem routes148 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (148+x)) 4 = true := Fast.routes_of (g := fun x => A.r (148+x)) (by decide +kernel)
theorem routes152 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (152+x)) 4 = true := Fast.routes_of (g := fun x => A.r (152+x)) (by decide +kernel)
theorem routes156 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (156+x)) 4 = true := Fast.routes_of (g := fun x => A.r (156+x)) (by decide +kernel)
theorem routes160 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (160+x)) 4 = true := Fast.routes_of (g := fun x => A.r (160+x)) (by decide +kernel)
theorem routes164 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (164+x)) 4 = true := Fast.routes_of (g := fun x => A.r (164+x)) (by decide +kernel)
theorem routes168 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (168+x)) 4 = true := Fast.routes_of (g := fun x => A.r (168+x)) (by decide +kernel)
theorem routes172 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (172+x)) 4 = true := Fast.routes_of (g := fun x => A.r (172+x)) (by decide +kernel)
theorem routes176 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (176+x)) 4 = true := Fast.routes_of (g := fun x => A.r (176+x)) (by decide +kernel)
theorem routes180 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (180+x)) 4 = true := Fast.routes_of (g := fun x => A.r (180+x)) (by decide +kernel)
theorem routes184 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (184+x)) 4 = true := Fast.routes_of (g := fun x => A.r (184+x)) (by decide +kernel)
theorem routes188 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (188+x)) 4 = true := Fast.routes_of (g := fun x => A.r (188+x)) (by decide +kernel)
theorem routes192 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (192+x)) 4 = true := Fast.routes_of (g := fun x => A.r (192+x)) (by decide +kernel)
theorem routes196 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (196+x)) 4 = true := Fast.routes_of (g := fun x => A.r (196+x)) (by decide +kernel)
theorem routes200 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (200+x)) 4 = true := Fast.routes_of (g := fun x => A.r (200+x)) (by decide +kernel)
theorem routes204 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (204+x)) 4 = true := Fast.routes_of (g := fun x => A.r (204+x)) (by decide +kernel)
theorem routes208 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (208+x)) 4 = true := Fast.routes_of (g := fun x => A.r (208+x)) (by decide +kernel)
theorem routes212 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (212+x)) 4 = true := Fast.routes_of (g := fun x => A.r (212+x)) (by decide +kernel)
theorem routes : A.routesOK = true := (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 212 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 208 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 204 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 200 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 196 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 192 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 188 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 184 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 180 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 176 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 172 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 168 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 164 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 160 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 156 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 152 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 148 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 144 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 140 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 136 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 132 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 128 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 124 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 120 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 116 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 112 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 108 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 104 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 100 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 96 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 92 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 88 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 84 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 80 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 76 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 72 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 68 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 64 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 60 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 56 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 52 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 48 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 44 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 40 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 36 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 32 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 28 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 24 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 20 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 16 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 12 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 8 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 4 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 0 4 (by rfl) routes0) routes4) routes8) routes12) routes16) routes20) routes24) routes28) routes32) routes36) routes40) routes44) routes48) routes52) routes56) routes60) routes64) routes68) routes72) routes76) routes80) routes84) routes88) routes92) routes96) routes100) routes104) routes108) routes112) routes116) routes120) routes124) routes128) routes132) routes136) routes140) routes144) routes148) routes152) routes156) routes160) routes164) routes168) routes172) routes176) routes180) routes184) routes188) routes192) routes196) routes200) routes204) routes208) routes212)
end B128
end Wits.Gaussian.V14.P1B94.Isolated
