/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP85TallyTrialBins_M

@[expose] public section

namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 60000
set_option maxHeartbeats 400000000

def unit430 : Nat := 2^430

structure RayRow where
  x : Int
  u : Int
  m : Nat
  a : Nat
  b : Nat
  d : Nat
  e : Nat
  q : Bool
  target : Int

def leftIndex (p : RayRow) : Int := p.u*135/(unit430:Int)
def anchor7 (p : RayRow) : Nat := (leftIndex p+7000).toNat
def tag7 (p : RayRow) : Nat :=
  p.m+(p.m*(p.u+64*unit430).toNat <<< 896)

def slide7 (a j : Nat) := Nat.shiftLeft a (Nat.mul slot j)
def drop7 (a j : Nat) := Nat.shiftRight a (Nat.mul slot j)
def take7 (a j : Nat) := Nat.mod a (slide7 1 j)
def cell7 (a j : Nat) := take7 (drop7 a j) 1

def lowMap7 (a : Nat) := a % (1 <<< 460)
def middleMap7 (a : Nat) := (a >>> 460) % (1 <<< 900)
def highMap7 (a : Nat) := a >>> 1360

def linear7 (u : Int) (a : Nat) :=
  (u + 64*unit430)*lowMap7 a - middleMap7 a
def square7 (u : Int) (a : Nat) :=
  (u + 64*unit430)^2*lowMap7 a - 2*(u + 64*unit430)*middleMap7 a + highMap7 a

def charge7 (p : RayRow) (r H K : Nat) : Int :=
  let j := 18204 - anchor7 p
  let y := cell7 (Nat.mul r H) j
  if p.q then
    let t := cell7 (Nat.mul r K) j
    let g := 2*135*(unit430:Int)^2*linear7 p.u y +
              (unit430:Int)*square7 p.u t - (8100*(unit430:Int)+p.u*135)*square7 p.u y
    (p.u-p.x)/25+g/(2*135^2*(unit430:Int)^3)
  else
    (p.u-p.x)^2/(25*(unit430:Int))+square7 p.u y/(135*(unit430:Int)^2)

def inDomain7 (p : RayRow) : Bool :=
  decide (-7000 ≤ leftIndex p ∧ leftIndex p ≤ 7000 ∧
          -64*(unit430:Int) ≤ p.u ∧ p.u ≤ 64*(unit430:Int) ∧ p.m ≤ unit430)

def rawPulse (c : Nat) (p : RayRow) := ribbon c p.a p.b p.d p.e

def acc7 (c H K s : Nat) : List RayRow → Nat × Bool
  | [] => (0,true)
  | p::ps =>
    let r := rawPulse c p
    let t := acc7 c H K s ps
    (slide7 (Nat.mul r (tag7 p)) (Nat.sub (anchor7 p) s) + t.1,
      inDomain7 p && Nat.ble s (anchor7 p) && charge7 p r H K == p.target && t.2)

def buildDensity7 (c : Nat) (rows : List RayRow) : Nat :=
  rows.foldl (fun a p => a + slide7 (rawPulse c p * tag7 p) (anchor7 p)) 0

def receiverSymbol (z h : Nat) := z + ((z*h + ((z*h*h) <<< 900)) <<< 460)
def receiverNode (d : Nat) := (d >>> 896) / (d % (1 <<< 896))

def reverseTree : Nat → Nat → Nat → Nat → Nat × Nat
  | 0,k,_,d =>
    let h := receiverNode d
    (receiverSymbol 1 h,receiverSymbol k h)
  | b+1,k,n,d =>
    if n == 1 then
      let h := receiverNode d
      (receiverSymbol 1 h,receiverSymbol k h)
    else
      let l := n >>> 1
      let a := reverseTree b k l (take7 d l)
      let z := reverseTree b (k+l) (n-l) (drop7 d l)
      (z.1 + slide7 a.1 (n-l),z.2 + slide7 a.2 (n-l))

def buildReceiver7 (c : Nat) (rows : List RayRow) :=
  let d := take7 (drop7 (buildDensity7 c rows) 2004) 16201
  reverseTree 15 0 16201 d

end Wits.Gaussian.V14.Phase
