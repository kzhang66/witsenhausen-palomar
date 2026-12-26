/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterGateRows
public import WitsBenchmark.V14FineGateTable

@[expose] public section

namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate
open GateCount
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
set_option Elab.async false

def riskUnits (s j : Nat) := min
  (if s < 5 then 6400 else if s < 7 then 6800 else 8800)
  (if s < 60 then if 198 ≤ j then 6400 else if 182 ≤ j then 8000 else 8800 else 8800)

def upperN (s i j : Nat) :=
  let z := i-j + (j-(i+1))
  min 160 ((riskUnits s j+399+(j+1)*(j+1)-z*z)/400)

def widthN (s i j : Nat) (fine : Bool) :=
  let z := i-j + (j-(i+1))
  let low := (4*j*j-5*(z+1)*(z+1))/2000
  upperN s i j - max low (if fine then levy i else 0)

def scanN (s : Nat) (fine : Bool) (j : Nat) :=
  block (fun i => widthN s (i+101) (j+48) fine) 379

private theorem accumulate {n x y : Nat} {f : Nat → Nat} (h : block f n = x)
    (step : block (fun j => f (n+j)) 5 = y) :
    block f (n+5) = x+y := by
  rw [block_add,h,step]

private theorem sum60true_0 : block (scanN 60 true) 0 = 0 := rfl
private theorem sum60true_5 : block (scanN 60 true) 5 = 0 :=
  accumulate (n:=0) (y:=0) sum60true_0 (by decide +kernel)
private theorem sum60true_10 : block (scanN 60 true) 10 = 0 :=
  accumulate (n:=5) (y:=0) sum60true_5 (by decide +kernel)
private theorem sum60true_15 : block (scanN 60 true) 15 = 0 :=
  accumulate (n:=10) (y:=0) sum60true_10 (by decide +kernel)
private theorem sum60true_20 : block (scanN 60 true) 20 = 6 :=
  accumulate (n:=15) (y:=6) sum60true_15 (by decide +kernel)
private theorem sum60true_25 : block (scanN 60 true) 25 = 178 :=
  accumulate (n:=20) (y:=172) sum60true_20 (by decide +kernel)
private theorem sum60true_30 : block (scanN 60 true) 30 = 893 :=
  accumulate (n:=25) (y:=715) sum60true_25 (by decide +kernel)
private theorem sum60true_35 : block (scanN 60 true) 35 = 2856 :=
  accumulate (n:=30) (y:=1963) sum60true_30 (by decide +kernel)
private theorem sum60true_40 : block (scanN 60 true) 40 = 6746 :=
  accumulate (n:=35) (y:=3890) sum60true_35 (by decide +kernel)
private theorem sum60true_45 : block (scanN 60 true) 45 = 12904 :=
  accumulate (n:=40) (y:=6158) sum60true_40 (by decide +kernel)
private theorem sum60true_50 : block (scanN 60 true) 50 = 21597 :=
  accumulate (n:=45) (y:=8693) sum60true_45 (by decide +kernel)
private theorem sum60true_55 : block (scanN 60 true) 55 = 33094 :=
  accumulate (n:=50) (y:=11497) sum60true_50 (by decide +kernel)
private theorem sum60true_60 : block (scanN 60 true) 60 = 47691 :=
  accumulate (n:=55) (y:=14597) sum60true_55 (by decide +kernel)
private theorem sum60true_65 : block (scanN 60 true) 65 = 65601 :=
  accumulate (n:=60) (y:=17910) sum60true_60 (by decide +kernel)
private theorem sum60true_70 : block (scanN 60 true) 70 = 86508 :=
  accumulate (n:=65) (y:=20907) sum60true_65 (by decide +kernel)
private theorem sum60true_75 : block (scanN 60 true) 75 = 109732 :=
  accumulate (n:=70) (y:=23224) sum60true_70 (by decide +kernel)
private theorem sum60true_80 : block (scanN 60 true) 80 = 135028 :=
  accumulate (n:=75) (y:=25296) sum60true_75 (by decide +kernel)
private theorem sum60true_85 : block (scanN 60 true) 85 = 162383 :=
  accumulate (n:=80) (y:=27355) sum60true_80 (by decide +kernel)
private theorem sum60true_90 : block (scanN 60 true) 90 = 191856 :=
  accumulate (n:=85) (y:=29473) sum60true_85 (by decide +kernel)
private theorem sum60true_95 : block (scanN 60 true) 95 = 223524 :=
  accumulate (n:=90) (y:=31668) sum60true_90 (by decide +kernel)
private theorem sum60true_100 : block (scanN 60 true) 100 = 257503 :=
  accumulate (n:=95) (y:=33979) sum60true_95 (by decide +kernel)
private theorem sum60true_105 : block (scanN 60 true) 105 = 293893 :=
  accumulate (n:=100) (y:=36390) sum60true_100 (by decide +kernel)
private theorem sum60true_110 : block (scanN 60 true) 110 = 332777 :=
  accumulate (n:=105) (y:=38884) sum60true_105 (by decide +kernel)
private theorem sum60true_115 : block (scanN 60 true) 115 = 374266 :=
  accumulate (n:=110) (y:=41489) sum60true_110 (by decide +kernel)
private theorem sum60true_120 : block (scanN 60 true) 120 = 418463 :=
  accumulate (n:=115) (y:=44197) sum60true_115 (by decide +kernel)
private theorem sum60true_125 : block (scanN 60 true) 125 = 465508 :=
  accumulate (n:=120) (y:=47045) sum60true_120 (by decide +kernel)
private theorem sum60true_130 : block (scanN 60 true) 130 = 515530 :=
  accumulate (n:=125) (y:=50022) sum60true_125 (by decide +kernel)
private theorem sum60true_135 : block (scanN 60 true) 135 = 568575 :=
  accumulate (n:=130) (y:=53045) sum60true_130 (by decide +kernel)
private theorem sum60true_140 : block (scanN 60 true) 140 = 624887 :=
  accumulate (n:=135) (y:=56312) sum60true_135 (by decide +kernel)
private theorem sum60true_145 : block (scanN 60 true) 145 = 684522 :=
  accumulate (n:=140) (y:=59635) sum60true_140 (by decide +kernel)
private theorem sum60true_150 : block (scanN 60 true) 150 = 747562 :=
  accumulate (n:=145) (y:=63040) sum60true_145 (by decide +kernel)
private theorem sum60true_155 : block (scanN 60 true) 155 = 814179 :=
  accumulate (n:=150) (y:=66617) sum60true_150 (by decide +kernel)
private theorem sum60true_160 : block (scanN 60 true) 160 = 884576 :=
  accumulate (n:=155) (y:=70397) sum60true_155 (by decide +kernel)
private theorem sum60true_165 : block (scanN 60 true) 165 = 958867 :=
  accumulate (n:=160) (y:=74291) sum60true_160 (by decide +kernel)
private theorem sum60true_170 : block (scanN 60 true) 170 = 1037111 :=
  accumulate (n:=165) (y:=78244) sum60true_165 (by decide +kernel)
private theorem sum60true_175 : block (scanN 60 true) 175 = 1119541 :=
  accumulate (n:=170) (y:=82430) sum60true_170 (by decide +kernel)
private theorem sum60true_180 : block (scanN 60 true) 180 = 1206244 :=
  accumulate (n:=175) (y:=86703) sum60true_175 (by decide +kernel)
theorem sum60true : block (scanN 60 true) 182 = 1242239 := by
  rw [show 182 = 180 + 2 by decide,block_add,sum60true_180]
  decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate
