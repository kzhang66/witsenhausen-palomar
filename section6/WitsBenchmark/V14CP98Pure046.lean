/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP98Pure045_F
public import WitsBenchmark.V14CP98Pure044

@[expose] public section

/- V14FitLaneScalar -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option Elab.async false

def part (p c : Nat) := p*c/10^8

def piece (b : Bool) (x s t d : Nat) :=
  let p := digit Gallop.stations (x+d)
  let a := capAt b s d
  part p a - part p (min (profile t d) a)

def dueSum (b : Bool) (x s t : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => dueSum b x s t i + piece b x s t (i+1)

def atBranch (v : Bool) (y k : Nat) :=
  decide (zone (turn v y) k ≠ turn v y)

def possible (v : Bool) (y : Nat) :=
  decide (turn v y = 700 ∨ turn v y = 763)

def unitSide (v f alt : Bool) (y k : Nat) : Int :=
  let z := turn v y
  let q := if f != v then leftRaw (if alt then (if z=700 then 1201 else 1202) else z) k
    else rightRaw z k
  if v then (q : Int)-bias
  else (digit (fastActual false f k) y : Int) + bias - q

def unitPay (f : Bool) (y p k : Nat) :=
  part (digit (if f then cachedML k else cachedMR k) y) p

def liveSide (v f a b : Bool) (x s t c k : Nat) :=
  let y := x+s
  unitSide v f a y k + unitPay f y (effective c b) k +
    (if f then (digit (funds b) (y-k-39) : Int) - dueSum b x s t (min (s-k-39) 73) else 0)

def pieceSide (v f a b : Bool) (x s t c k : Nat) :=
  if f = v ∧ atBranch v (x+s) k ≠ a then (1000000000000 : Int)
  else liveSide v f a b x s t c k

def leastSide (p : Nat → Int) (e : Bool) : Nat → Int
  | 0 => 1000000000000
  | k+1 => min (if e ∧ k=43 then 1000000000000 else p k) (leastSide p e k)

def bill (v b : Bool) (x s t c : Nat) :=
  (digit (funds false) x : Int) + charge c b + digit (funds b) (x+s-90)
    - redPart v x (x+s) t - digit (funds false) (x+s-90)

def hardRow (b : Bool) (x s c : Nat) :=
  decide (x+s = 306 ∧ effective c b = 32108)

def edgeProbe (v a b : Bool) (x s t c : Nat) :=
  let P := pieceSide v true a b x s t c
  let Q := pieceSide v false a b x s t c
  let d := bill v b x s t c
  if hardRow b x s c then
    decide (d ≤ leastSide P true 51 + leastSide Q false 51 ∧
      d ≤ leastSide P false 51 + leastSide Q true 51 ∧
      d ≤ P 43 + Q 43 + 147)
  else decide (d ≤ leastSide P false 51 + leastSide Q false 51)

def focus (v b : Bool) (x s t c : Nat) :=
  edgeProbe v false b x s t c &&
    (if possible v (x+s) then edgeProbe v true b x s t c else true)

def inspectRow (b : Bool) (x s t c : Nat) :=
  focus false b x s t c && focus true b x s t c

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitLaneWindows -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

def exclude (s t : Nat) (b : Bool) : List Nat :=
  if s=111 then
    if t=6 ∧ b=false then [922, 923] else
    []
  else
  if s=112 then
    if t=6 ∧ b=false then [923] else
    []
  else
  if s=113 then
    if t=6 ∧ b=false then [923] else
    []
  else
  if s=114 then
    if t=6 ∧ b=false then [923] else
    []
  else
  if s=115 then
    if t=1 ∧ b=false then [895] else
    if t=6 ∧ b=false then [923] else
    []
  else
  if s=116 then
    if t=0 ∧ b=false then [853, 854, 884, 885, 886, 887, 908, 1065] else
    if t=1 ∧ b=false then [895] else
    []
  else
  if s=117 then
    if t=0 ∧ b=false then [852, 853, 854, 883, 884, 885, 886, 908, 1064, 1065] else
    if t=1 ∧ b=false then [895] else
    []
  else
  if s=118 then
    if t=0 ∧ b=false then [851, 852, 853, 854, 882, 883, 884, 885, 886, 908, 1065, 1066] else
    if t=1 ∧ b=false then [895] else
    []
  else
  if s=119 then
    if t=0 ∧ b=false then [850, 851, 852, 853, 854, 855, 882, 883, 884, 885, 886, 908, 1065] else
    if t=1 ∧ b=false then [895] else
    []
  else
  if s=120 then
    if t=0 ∧ b=false then [850, 851, 852, 853, 854, 855, 881, 882, 883, 884, 885, 886, 887, 908, 1064, 1065] else
    if t=1 ∧ b=false then [895] else
    []
  else
  if s=121 then
    if t=0 ∧ b=false then [849, 850, 851, 852, 853, 854, 855, 882, 884, 885, 886, 887, 908, 1065] else
    if t=1 ∧ b=false then [895] else
    []
  else
  if s=122 then
    if t=0 ∧ b=false then [849, 850, 851, 852, 853, 854, 855, 881, 884, 885, 886, 887, 908, 1065] else
    if t=1 ∧ b=false then [895] else
    []
  else
  if s=123 then
    if t=0 ∧ b=false then [849, 850, 851, 852, 853, 854, 884, 885, 886, 907, 908, 1065] else
    if t=1 ∧ b=false then [895] else
    []
  else
  if s=124 then
    if t=0 ∧ b=false then [849, 850, 851, 852, 853, 854, 883, 884, 885, 886, 906, 907, 908, 1065] else
    if t=1 ∧ b=false then [895] else
    []
  else
  if s=125 then
    if t=0 ∧ b=false then [850, 851, 852, 853, 883, 884, 885, 886, 907, 908, 1065] else
    if t=1 ∧ b=false then [895] else
    []
  else
  if s=126 then
    if t=0 ∧ b=false then [851, 852, 853, 884, 885, 908, 1065] else
    if t=1 ∧ b=false then [895] else
    []
  else
  if s=127 then
    if t=0 ∧ b=false then [851, 852, 853, 884, 885, 886, 908, 1065] else
    if t=1 ∧ b=false then [895] else
    []
  else
  if s=128 then
    if t=0 ∧ b=false then [851, 852, 853, 884, 885, 886, 1065] else
    []
  else
  if s=129 then
    if t=0 ∧ b=false then [852, 853, 854, 884, 885, 1065] else
    []
  else
  if s=130 then
    if t=0 ∧ b=false then [852, 853, 854, 1065] else
    []
  else
  if s=131 then
    if t=0 ∧ b=false then [852, 853, 1065] else
    []
  else
  if s=132 then
    if t=0 ∧ b=false then [1065] else
    []
  else
  if s=133 then
    if t=0 ∧ b=false then [1065] else
    []
  else
  if s=134 then
    if t=0 ∧ b=false then [1065] else
    []
  else
  if s=135 then
    if t=0 ∧ b=false then [1065] else
    []
  else
  if s=145 then
    if t=0 ∧ b=true then [292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305] else
    if t=1 ∧ b=true then [292, 293, 294, 295, 296, 297, 298] else
    []
  else
  if s=148 then
    if t=0 ∧ b=true then [352] else
    []
  else
  if s=149 then
    if t=0 ∧ b=true then [351, 352, 353] else
    []
  else
  if s=150 then
    if t=0 ∧ b=true then [350, 351, 352, 353] else
    []
  else
  if s=151 then
    if t=0 ∧ b=true then [315, 349, 350, 351] else
    []
  else
  if s=152 then
    if t=0 ∧ b=true then [315, 316, 348, 349] else
    if t=1 ∧ b=true then [305] else
    []
  else
  if s=153 then
    if t=0 ∧ b=true then [315, 316, 317, 347, 348] else
    if t=1 ∧ b=true then [305] else
    []
  else
  if s=154 then
    if t=0 ∧ b=true then [315, 316, 346] else
    []
  else
  if s=155 then
    if t=0 ∧ b=true then [315] else
    []
  else
  if s=171 then
    if t=0 ∧ b=true then [135, 148] else
    []
  else
  []

def firstLegal (s : Nat) : Nat :=
  if s=102 then 18 else
  if s=103 then 17 else
  if s=104 then 15 else
  if s=105 then 14 else
  if s=106 then 12 else
  if s=107 then 11 else
  if s=108 then 10 else
  if s=109 then 8 else
  if s=110 then 7 else
  if s=111 then 6 else
  if s=112 then 4 else
  if s=113 then 3 else
  if s=114 then 2 else
  if s=115 then 1 else
  0

def maskOut : List Nat → Nat
  | [] => 0
  | x::xs => (360000000000 <<< (64*x)) ||| maskOut xs

def subTest (s t : Nat) (b : Bool) :=
  let c := Anchor.fee s t
  if b ∧ 1450000 ≤ c then true else
  let xs := exclude s t b
  suite (choosePages b (effective c b)) b s t c (maskOut xs) &&
    xs.all (fun x => inspectRow b x s t c)

def perRow (s t : Nat) :=
  if t < firstLegal s then true else subTest s t false && subTest s t true


def batch (s : Nat) : Nat → Bool
  | 0 => true
  | k+1 => perRow (s+k/19) (k%19) && batch s k

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareACase117 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch117 : batch 117 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareACase145 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch145 : batch 145 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareACase171 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch171 : batch 171 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareACase199 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch199 : batch 199 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow102 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch102 : batch 102 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow103 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch103 : batch 103 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow104 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch104 : batch 104 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow105 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch105 : batch 105 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow106 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch106 : batch 106 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow107 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch107 : batch 107 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow108 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch108 : batch 108 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow109 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch109 : batch 109 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow110 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch110 : batch 110 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow111 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch111 : batch 111 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow112 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch112 : batch 112 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow113 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch113 : batch 113 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow114 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch114 : batch 114 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow115 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch115 : batch 115 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow116 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch116 : batch 116 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow118 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch118 : batch 118 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow119 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch119 : batch 119 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow120 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch120 : batch 120 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow121 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch121 : batch 121 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow122 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch122 : batch 122 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow123 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch123 : batch 123 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow124 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch124 : batch 124 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow125 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch125 : batch 125 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end

/- V14FitBareDRow126 -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option maxHeartbeats 3000000
set_option maxRecDepth 2300
set_option Elab.async false

theorem checkedBatch126 : batch 126 19 = true := by decide +kernel

end Wits.Gaussian.V14.FitPath.Affine.Mix
end
