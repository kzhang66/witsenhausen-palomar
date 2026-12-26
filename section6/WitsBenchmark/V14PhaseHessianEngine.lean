/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP85TallyTrialBins_M

@[expose] public section

namespace Wits.Gaussian.V14.Phase.Hessian.Engine

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 20000

def width : Nat := 1536
def radix : Nat := 2^1536
def copies : Nat := (2^(1536*11)-1)/(radix-1)
def offset : Nat := 2^1535
def guard : Nat := 2^1000
def down : Nat := 964
def outMask : Nat := copies * (2^(1536-964)-1)
def band : Nat := 1536*11

def sat (u v : Nat) : Nat :=
  let w := Nat.sub (Nat.add (Nat.mul copies offset) u) v
  let m := Nat.land (Nat.shiftRight w 1535) copies
  Nat.land w (Nat.mul m (Nat.sub offset 1))

def signed (a : Parts) : Parts :=
  ⟨sat a.lp a.ln,sat a.ln a.lp,sat a.hp a.hn,sat a.hn a.hp⟩

def narrow (v : Nat) : Nat := Nat.land (Nat.shiftRight v down) outMask

def quotient (t : Parts) (p q : Nat) : Parts :=
  let h := scalePositive (signed t) p q
  ⟨narrow h.lp,Nat.add (narrow h.ln) copies,Nat.add (narrow h.hp) copies,narrow h.hn⟩

def flip (d : Parts) : Parts := ⟨d.hn,d.hp,d.ln,d.lp⟩

def diff (d h : Parts) := normalized (addRaw d (flip h))

def scale (d : Parts) (p : Nat) := scalePositive d p p

def mono (x : Nat) : Parts := ⟨x,0,x,0⟩

def signedMono (x y : Nat) : Parts :=
  let p := Nat.sub x y
  let q := Nat.sub y x
  ⟨p,q,p,q⟩

def pad (v : Nat) : Parts := ⟨0,v,v,0⟩

def inflate (d : Parts) (v : Nat) := normalized (addRaw d (pad v))

def upper (d : Parts) := Nat.max d.ln d.hp

def left (d : Parts) (s : Nat) : Parts :=
  ⟨Nat.shiftLeft d.lp s,Nat.shiftLeft d.ln s,Nat.shiftLeft d.hp s,Nat.shiftLeft d.hn s⟩

def concatenate (hi lo : Parts) (s : Nat) := addRaw (left hi s) lo

def T : Nat := 125*2^60
def pitch : Nat := 125*4096
def P : Nat := 40320*pitch^8
def phiScale : Nat := 2^384
def mScale : Nat := 2^104
def liftDen : Nat := 2^105

structure Powers where
  last : Nat
  moments : Nat
  even : Nat
  odd : Nat

def buildPower (s : Nat) : Nat → Powers
  | 0 => ⟨P,P,P,0⟩
  | n+1 =>
    let a := buildPower s n
    let b := Nat.div (Nat.mul a.last s) (Nat.mul (n+1) pitch)
    let c := Nat.add (Nat.shiftLeft a.moments 384) b
    let x := Nat.shiftLeft a.even band
    let y := Nat.shiftLeft a.odd band
    if n%2=0 then ⟨b,c,x,Nat.add y b⟩ else ⟨b,c,Nat.add x b,y⟩

def absN (x y : Nat) := Nat.add (Nat.sub x y) (Nat.sub y x)

def highError (s last hi : Nat) :=
  let a := Nat.mul (Nat.mul 5 s) last
  let d := Nat.mul 18 pitch
  Nat.mul hi (Nat.div (Nat.add a (Nat.sub d 1)) d)

def rowTerms (d₀ d₁ H : Parts) : Parts :=
  let u := partsProduct d₀ H
  let v := partsProduct d₁ H
  let w := flip (scale H (T*T))
  concatenate (concatenate u v band) w band

def allTerms (neg : Bool) (a : Powers) (p q : Nat) (terms : Parts) : Parts :=
  let x := scalePositive terms p q
  if neg then addRaw (scale x a.even) (scale (flip x) a.odd)
  else scale x (Nat.add a.even a.odd)

theorem packet_guard_sanity :
    sat (copies*15 + 17) (copies*18) = 14 ∧
      narrow (Nat.shiftLeft (copies*37) down) = copies*37 := by
  decide +kernel

end Wits.Gaussian.V14.Phase.Hessian.Engine
