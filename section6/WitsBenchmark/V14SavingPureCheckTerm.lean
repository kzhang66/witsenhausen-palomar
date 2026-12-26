/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureExp

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

def two68 : Nat := 295147905179352825856
def normLo : Nat := 3989422804014326779
def normHi : Nat := 3989422804014326780
def bellLo (i : Nat) := normLo * loE (25*i*i) / 10000000000000000000
def bellHi (i : Nat) := normHi * hiE (25*i*i) / 10000000000000000000 + 1
def trialLo (l w h i : Nat) :=
  l*w*Q*Q / (10*(w*Q+hiE (1000*l*(h-(i+1)))*two68))
def barLo (f a : Nat) :=
  let d := 200*Q-a*f
  f - (5*d*d/(734*a*Q)+1)
def blockTerm (l w h i : Nat) :=
  let b := barLo (trialLo l w h i) (999-i)
  bellLo (1000-i)*b*b / (Q*Q)

def blockTotal (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => blockTotal f n + f n

def trialOK (l k w h : Nat) : Prop :=
  2*(k+1)*Q < blockTotal (blockTerm l w h) h
instance (l k w h : Nat) : Decidable (trialOK l k w h) := by unfold trialOK;infer_instance

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
