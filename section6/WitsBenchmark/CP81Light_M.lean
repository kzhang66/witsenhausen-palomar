/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14PhasePackFrame

@[expose] public section

/-! ### CP81Light -/
section
namespace Wits.Gaussian.V14.Phase.Light
set_option maxRecDepth 60000
set_option maxHeartbeats 60000000
set_option Elab.async false
set_option autoImplicit false
def unroll0 : Engine := fun r c a0 b0 =>
  let a1 := Nat.shiftRight (Nat.mul a0 b0) 430
  let b1 := Nat.shiftRight (Nat.mul b0 c) 430
  let a2 := Nat.shiftRight (Nat.mul a1 b1) 430
  let b2 := Nat.shiftRight (Nat.mul b1 c) 430
  let a3 := Nat.shiftRight (Nat.mul a2 b2) 430
  let b3 := Nat.shiftRight (Nat.mul b2 c) 430
  let a4 := Nat.shiftRight (Nat.mul a3 b3) 430
  let b4 := Nat.shiftRight (Nat.mul b3 c) 430
  let a5 := Nat.shiftRight (Nat.mul a4 b4) 430
  let b5 := Nat.shiftRight (Nat.mul b4 c) 430
  let a6 := Nat.shiftRight (Nat.mul a5 b5) 430
  let b6 := Nat.shiftRight (Nat.mul b5 c) 430
  let a7 := Nat.shiftRight (Nat.mul a6 b6) 430
  let b7 := Nat.shiftRight (Nat.mul b6 c) 430
  let a8 := Nat.shiftRight (Nat.mul a7 b7) 430
  let b8 := Nat.shiftRight (Nat.mul b7 c) 430
  let a9 := Nat.shiftRight (Nat.mul a8 b8) 430
  let b9 := Nat.shiftRight (Nat.mul b8 c) 430
  let a10 := Nat.shiftRight (Nat.mul a9 b9) 430
  let b10 := Nat.shiftRight (Nat.mul b9 c) 430
  let a11 := Nat.shiftRight (Nat.mul a10 b10) 430
  let b11 := Nat.shiftRight (Nat.mul b10 c) 430
  let a12 := Nat.shiftRight (Nat.mul a11 b11) 430
  let b12 := Nat.shiftRight (Nat.mul b11 c) 430
  let a13 := Nat.shiftRight (Nat.mul a12 b12) 430
  let b13 := Nat.shiftRight (Nat.mul b12 c) 430
  let a14 := Nat.shiftRight (Nat.mul a13 b13) 430
  let b14 := Nat.shiftRight (Nat.mul b13 c) 430
  let a15 := Nat.shiftRight (Nat.mul a14 b14) 430
  let b15 := Nat.shiftRight (Nat.mul b14 c) 430
  let a16 := Nat.shiftRight (Nat.mul a15 b15) 430
  let b16 := Nat.shiftRight (Nat.mul b15 c) 430
  let a17 := Nat.shiftRight (Nat.mul a16 b16) 430
  let b17 := Nat.shiftRight (Nat.mul b16 c) 430
  let a18 := Nat.shiftRight (Nat.mul a17 b17) 430
  let b18 := Nat.shiftRight (Nat.mul b17 c) 430
  let a19 := Nat.shiftRight (Nat.mul a18 b18) 430
  let b19 := Nat.shiftRight (Nat.mul b18 c) 430
  let a20 := Nat.shiftRight (Nat.mul a19 b19) 430
  let b20 := Nat.shiftRight (Nat.mul b19 c) 430
  let a21 := Nat.shiftRight (Nat.mul a20 b20) 430
  let b21 := Nat.shiftRight (Nat.mul b20 c) 430
  let a22 := Nat.shiftRight (Nat.mul a21 b21) 430
  let b22 := Nat.shiftRight (Nat.mul b21 c) 430
  let a23 := Nat.shiftRight (Nat.mul a22 b22) 430
  let b23 := Nat.shiftRight (Nat.mul b22 c) 430
  let a24 := Nat.shiftRight (Nat.mul a23 b23) 430
  let b24 := Nat.shiftRight (Nat.mul b23 c) 430
  let a25 := Nat.shiftRight (Nat.mul a24 b24) 430
  let b25 := Nat.shiftRight (Nat.mul b24 c) 430
  let a26 := Nat.shiftRight (Nat.mul a25 b25) 430
  let b26 := Nat.shiftRight (Nat.mul b25 c) 430
  let a27 := Nat.shiftRight (Nat.mul a26 b26) 430
  let b27 := Nat.shiftRight (Nat.mul b26 c) 430
  (a27,b27,(appendWord r 1 26 a0 (appendWord r 1 25 a1 (appendWord r 1 24 a2 (appendWord r 1 23 a3 (appendWord r 1 22 a4 (appendWord r 1 21 a5 (appendWord r 1 20 a6 (appendWord r 1 19 a7 (appendWord r 1 18 a8 (appendWord r 1 17 a9 (appendWord r 1 16 a10 (appendWord r 1 15 a11 (appendWord r 1 14 a12 (appendWord r 1 13 a13 (appendWord r 1 12 a14 (appendWord r 1 11 a15 (appendWord r 1 10 a16 (appendWord r 1 9 a17 (appendWord r 1 8 a18 (appendWord r 1 7 a19 (appendWord r 1 6 a20 (appendWord r 1 5 a21 (appendWord r 1 4 a22 (appendWord r 1 3 a23 (appendWord r 1 2 a24 (appendWord r 1 1 a25 (appendWord r 1 0 a26 0))))))))))))))))))))))))))))

def unroll1 : Engine := fun r c a b =>
  let s := unroll0 r c a b
  let t := unroll0 r c s.1 s.2.1
  (t.1,t.2.1,if r then Nat.add s.2.2 (Nat.shiftLeft t.2.2 74304)
    else Nat.add (Nat.shiftLeft s.2.2 74304) t.2.2)

def unroll2 : Engine := fun r c a b =>
  let s := unroll1 r c a b
  let t := unroll1 r c s.1 s.2.1
  (t.1,t.2.1,if r then Nat.add s.2.2 (Nat.shiftLeft t.2.2 148608)
    else Nat.add (Nat.shiftLeft s.2.2 148608) t.2.2)

def unroll3 : Engine := fun r c a b =>
  let s := unroll2 r c a b
  let t := unroll2 r c s.1 s.2.1
  (t.1,t.2.1,if r then Nat.add s.2.2 (Nat.shiftLeft t.2.2 297216)
    else Nat.add (Nat.shiftLeft s.2.2 297216) t.2.2)

def unroll4 : Engine := fun r c a b =>
  let s := unroll3 r c a b
  let t := unroll3 r c s.1 s.2.1
  (t.1,t.2.1,if r then Nat.add s.2.2 (Nat.shiftLeft t.2.2 594432)
    else Nat.add (Nat.shiftLeft s.2.2 594432) t.2.2)

def unroll5 : Engine := fun r c a b =>
  let s := unroll4 r c a b
  let t := unroll4 r c s.1 s.2.1
  (t.1,t.2.1,if r then Nat.add s.2.2 (Nat.shiftLeft t.2.2 1188864)
    else Nat.add (Nat.shiftLeft s.2.2 1188864) t.2.2)

def unroll6 : Engine := fun r c a b =>
  let s := unroll5 r c a b
  let t := unroll5 r c s.1 s.2.1
  (t.1,t.2.1,if r then Nat.add s.2.2 (Nat.shiftLeft t.2.2 2377728)
    else Nat.add (Nat.shiftLeft s.2.2 2377728) t.2.2)

def unroll3105 : Engine :=
  composeBlock 1728 1377 unroll6
  (composeBlock 864 513 unroll5
  (composeBlock 432 81 unroll4
  (composeBlock 54 27 unroll1 unroll0)))

def unrollRibbon (c a b d e : Nat) : Nat :=
  Nat.add (unroll3105 false c a b).2.2
    (Nat.shiftLeft (unroll3105 true c d e).2.2 8544960)

def maskWord7 (x j : Nat) := Nat.land x (Nat.sub (slide7 1 j) 1)

def maskedCell7 (r x j : Nat) : Nat :=
  let l := j - 6210
  let h := j - l
  let v := maskWord7 (drop7 x l) (h+1)
  let g := Nat.mul r v
  let t := drop7 g h
  if t == drop7 (g+r) h then take7 t 1 else cell7 (Nat.mul r x) j

def maskedCharge7 (p : RayRow) (r H K : Nat) : Int :=
  let j := 18204 - anchor7 p
  let y := maskedCell7 r H j
  if p.q then
    let t := maskedCell7 r K j
    let g := 2*135*(unit430:Int)^2*linear7 p.u y +
              (unit430:Int)*square7 p.u t - (8100*(unit430:Int)+p.u*135)*square7 p.u y
    (p.u-p.x)/25+g/(2*135^2*(unit430:Int)^3)
  else
    (p.u-p.x)^2/(25*(unit430:Int))+square7 p.u y/(135*(unit430:Int)^2)

def unrollAcc7 (c H K s : Nat) : List RayRow → Nat × Bool
  | [] => (0,true)
  | p::ps =>
    let r := unrollRibbon c p.a p.b p.d p.e
    let t := unrollAcc7 c H K s ps
    (slide7 (Nat.mul r (tag7 p)) (Nat.sub (anchor7 p) s) + t.1,
      inDomain7 p && Nat.ble s (anchor7 p) && maskedCharge7 p r H K == p.target && t.2)

abbrev Pair := RayRow × Int
def second (x : Pair) : RayRow :=
  ⟨x.1.x,x.1.u,0,x.1.a,x.1.b,x.1.d,x.1.e,false,x.2⟩

/-- The same 430-bit ribbon and masked receiver lookup are used for both charges.
Only the first row of the pair contributes to the density. -/
def paired (c H K s : Nat) : List Pair → Nat × Bool
  | [] => (0,true)
  | x::xs =>
    let p := x.1
    let r := unrollRibbon c p.a p.b p.d p.e
    let t := paired c H K s xs
    (slide7 (Nat.mul r (tag7 p)) (Nat.sub (anchor7 p) s) + t.1,
      inDomain7 p && Nat.ble s (anchor7 p) && maskedCharge7 p r H K == p.target &&
      inDomain7 (second x) && maskedCharge7 (second x) r H K == x.2 && t.2)

end Wits.Gaussian.V14.Phase.Light
end

/-! ### V14PhaseBinary -/
section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200


/-- At scale 2^430 all nonzero entries have leading bit in 320..447. -/
def exponent64 (a : Nat) : Nat → Nat → Nat
  | 0, lo => lo
  | k+1, lo =>
    let mid := lo+2^k
    exponent64 a k (if 2^mid ≤ a then mid else lo)

/-- Positive IEEE 754 binary64 bit pattern. The normal exponent is
b - 430 + 1023, and the scaled mantissa includes the implicit bit. -/
def positiveWord64 (a : Nat) : Nat :=
  if a = 0 then 0 else
  let b := exponent64 a 7 320
  let step := 2^(b-52)
  (b+592)*2^52 + (a+step/2)/step

def word64 (a : Int) : Nat :=
  positiveWord64 a.natAbs + (if a < 0 then 2^63 else 0)

def magnitude64 (w : Nat) : Nat :=
  if w = 0 then 0 else
  (2^52 + w % 2^52)*2^(w / 2^52 - 645)

def decode64 (w : Nat) : Int :=
  let a := (magnitude64 (w % 2^63):Int)
  if w < 2^63 then a else -a

/-- Check the strict inequalities at the two adjacent binary64
midpoints. None of these entries requires a tie-breaking rule. -/
def nearest64 (a : Int) : Bool :=
  let w := positiveWord64 a.natAbs
  if a = 0 then decide (word64 a = 0) else
  decide (646*2^52 < w ∧ w+1 < 2047*2^52 ∧
    magnitude64 (w-1)+magnitude64 w < 2*a.natAbs ∧
    2*a.natAbs < magnitude64 w+magnitude64 (w+1))

def close64 (a : Int) : Bool :=
  nearest64 a && decide ((decode64 (word64 a)-a).natAbs*10^12 < unit430)

def mass64 (m : Int) : Bool :=
  nearest64 m && decide (m = 0 ∨
    (unit430:Int) < m*10^28 ∧ (decode64 (word64 m)-m).natAbs*10^13 < m.toNat)

def fields64 (x u m : Int) : Bool :=
  close64 x && close64 u && mass64 m

def check64 (p : RayRow) : Bool := fields64 p.x p.u p.m

end Wits.Gaussian.V14.Phase
end
