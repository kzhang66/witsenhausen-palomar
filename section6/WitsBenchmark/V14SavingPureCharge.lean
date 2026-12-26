/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureCheckTerm
public import WitsBenchmark.V14SavingPureAssess

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc
set_option maxHeartbeats 240000000
set_option maxRecDepth 12000
set_option Elab.async false

def bellNode (i : Nat) := bellHi (max (999-i) (i-1000))

def positiveExp (n : Nat) := if loE n = 0 then 1000*Q else Q*Q / loE n + 1
def ratioHi (j i : Nat) :=
  let a := 250*j*i
  let b := 250*j*999 + 625*j*j
  if a ≤ b then hiE (b-a) else positiveExp (a-b)

def upU (m w h i : Nat) := m*w*hiE (1000*m*(i-h))/(10*two68)+1
def upperQuad (l b j : Nat) :=
  l*b*Q*j*j/(1600*(l*Q-b*scale))+1
def upperLinear (u m l b j : Nat) :=
  (u*(80*j*m+10*j*j)/(1600*m)+1) +
    (u*u*(b*scale-l*Q)/(l*b*Q)+1)

def rate (m l j cut : Nat) (f : Nat → Nat × Nat) (i : Nat) :=
  if i < cut then upperQuad l (min (ratioHi j i) (ratioHi j (cut-1))) j
  else let u := f i
       upperLinear (upU m u.2 u.1 i) m l (ratioHi j i) j

def spread (m l j cut : Nat) (f : Nat → Nat × Nat) (i : Nat) :=
  bellNode i*rate m l j cut f i
def lowEnough (l j cut : Nat) := ratioHi j (cut-1)*scale < l*Q
instance (l j cut : Nat) : Decidable (lowEnough l j cut) := by unfold lowEnough;infer_instance
def fits (p j total : Nat) : Prop :=
  200000*total*scale + j*scale*Q*Q ≤ 40000000*p*Q*Q
instance (p j total : Nat) : Decidable (fits p j total) := by unfold fits;infer_instance

end Wits.Gaussian.V14.Saving.Hard.Price.Acc
