/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BP94_M
public import WitsBenchmark.P94Sheet139

@[expose] public section

namespace Wits.Gaussian.V14.P1B94.Isolated
open Wits.Gaussian.V14.Geo.Bare
local notation "ℕ" => Nat
set_option maxRecDepth 55000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace B139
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
theorem lockedScan448 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (448+x)) 32 = true := Fast.tickets_of (g := fun x => 448+x) (by decide +kernel)
theorem lockedScan480 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (480+x)) 32 = true := Fast.tickets_of (g := fun x => 480+x) (by decide +kernel)
theorem lockedScan512 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (512+x)) 32 = true := Fast.tickets_of (g := fun x => 512+x) (by decide +kernel)
theorem lockedScan544 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (544+x)) 32 = true := Fast.tickets_of (g := fun x => 544+x) (by decide +kernel)
theorem lockedScan576 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (576+x)) 32 = true := Fast.tickets_of (g := fun x => 576+x) (by decide +kernel)
theorem lockedScan608 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (608+x)) 32 = true := Fast.tickets_of (g := fun x => 608+x) (by decide +kernel)
theorem lockedScan640 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (640+x)) 32 = true := Fast.tickets_of (g := fun x => 640+x) (by decide +kernel)
theorem lockedScan672 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (672+x)) 32 = true := Fast.tickets_of (g := fun x => 672+x) (by decide +kernel)
theorem lockedScan704 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (704+x)) 32 = true := Fast.tickets_of (g := fun x => 704+x) (by decide +kernel)
theorem lockedScan736 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (736+x)) 32 = true := Fast.tickets_of (g := fun x => 736+x) (by decide +kernel)
theorem lockedScan768 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (768+x)) 32 = true := Fast.tickets_of (g := fun x => 768+x) (by decide +kernel)
theorem lockedScan800 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (800+x)) 32 = true := Fast.tickets_of (g := fun x => 800+x) (by decide +kernel)
theorem lockedScan832 : inspectAll (fun x => ((fun h => ticketOK (ticket A.W A.tokens h))) (832+x)) 19 = true := Fast.tickets_of (g := fun x => 832+x) (by decide +kernel)
theorem lockedScan : inspectAll (fun h => ticketOK (ticket A.W A.tokens h)) A.tokens = true := (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 832 19 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 800 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 768 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 736 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 704 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 672 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 640 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 608 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 576 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 544 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 512 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 480 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 448 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 416 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 384 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 352 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 320 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 288 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 256 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 224 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 192 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 160 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 128 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 96 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 64 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 32 32 (join (f:=(fun h => ticketOK (ticket A.W A.tokens h))) 0 32 (by rfl) lockedScan0) lockedScan32) lockedScan64) lockedScan96) lockedScan128) lockedScan160) lockedScan192) lockedScan224) lockedScan256) lockedScan288) lockedScan320) lockedScan352) lockedScan384) lockedScan416) lockedScan448) lockedScan480) lockedScan512) lockedScan544) lockedScan576) lockedScan608) lockedScan640) lockedScan672) lockedScan704) lockedScan736) lockedScan768) lockedScan800) lockedScan832)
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
theorem routes156 : inspectAll (fun x => ((fun h => (A.r h).approved (ticket A.W A.tokens))) (156+x)) 2 = true := Fast.routes_of (g := fun x => A.r (156+x)) (by decide +kernel)
theorem routes : A.routesOK = true := (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 156 2 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 152 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 148 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 144 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 140 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 136 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 132 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 128 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 124 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 120 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 116 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 112 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 108 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 104 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 100 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 96 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 92 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 88 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 84 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 80 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 76 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 72 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 68 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 64 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 60 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 56 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 52 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 48 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 44 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 40 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 36 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 32 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 28 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 24 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 20 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 16 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 12 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 8 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 4 4 (join (f:=(fun h => (A.r h).approved (ticket A.W A.tokens))) 0 4 (by rfl) routes0) routes4) routes8) routes12) routes16) routes20) routes24) routes28) routes32) routes36) routes40) routes44) routes48) routes52) routes56) routes60) routes64) routes68) routes72) routes76) routes80) routes84) routes88) routes92) routes96) routes100) routes104) routes108) routes112) routes116) routes120) routes124) routes128) routes132) routes136) routes140) routes144) routes148) routes152) routes156)
end B139
end Wits.Gaussian.V14.P1B94.Isolated
