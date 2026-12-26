/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP83LiteralCalcRapid

@[expose] public section

namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored.Tally
open Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Precise.Fast
open Wits.Gaussian.V14.Adjacent.OneSided.Fees.Fixed.Precise.Fast.Unroll
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option autoImplicit false
set_option Elab.async false
inductive CenterRange
| early | middle | late
def rapidHigh := upper
def rapidLow := lower
def argW (a l : Int) (i : Nat) : Int :=
  -(4*10^30)*((i:Int)-l)*(2*a+((i:Int)-l))
def negMean (l S : Int) (i : Nat) := max (-(S*10^13)*min ((i:Int)-l) 0) 0
def posMean (l T W : Int) (i : Nat) :=
  max (min (W*10^15) (T*10^13*max ((i:Int)+1-l) 0)) 0
def motion (S T W x : Int) :=
  S*10^13*min x 0 + min (W*10^15) (T*10^13*max x 0)
def negPower (l S T W D : Int) (i : Nat) :=
  max (-motion S T W ((i:Int)-l)-D) 0 ^ 2
def posPower (l S T W D : Int) (i : Nat) :=
  max (motion S T W ((i:Int)+1-l)+D) 0 ^ 2
def capInt (w b e m₁ m₂ : Int) := max (m₁*(b+m₁)) ((w+m₂)*(e+m₂))
def tiltInt (w b e m₁ m₂ y : Int) := max (capInt w b e m₁ m₂) ((m₁+y)*(b+m₁))
def tiltArg (l S T W w b e m₁ m₂ : Int) (i : Nat) :=
  twice (tiltInt w b e m₁ m₂ (motion S T W ((i:Int)+1-l)))
structure Trial where
  w : Int
  W : Int
  S : Int
  T : Int
  U : Int
  t : Int
  A : Int
  α : Int
  l : Nat
  β : Nat
  m₁ : Int
  m₂ : Int
  V : Int
  F : Int
  v : Int
  d : Int
  vl : Int
  vr : Int
  fl : Int
  fr : Int
def inScale (u : Int) := u*10^15
def rapidBalance (a l U : Int) (g : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => rapidBalance a l U g i+U*rapidLow (argW a l (i+1))-g i*rapidHigh (argW a l i)
def Trial.Fast (r : Trial) :=
  0 ≤ rapidBalance r.A r.β r.m₁ (negMean r.β r.S) (r.β+230) ∧
  0 ≤ rapidBalance r.α r.l r.m₂ (posMean r.l r.T r.W) (r.l+575) ∧
  0 ≤ rapidBalance r.A r.β (r.vl*s) (negPower r.β r.S r.T r.W r.v) (r.β+230) ∧
  0 ≤ rapidBalance r.α r.l (r.vr*s) (posPower r.l r.S r.T r.W r.v) (r.l+575) ∧
  0 ≤ rapidBalance r.A r.β (r.fl*s) (negPower r.β r.S r.T r.W r.d) (r.β+230) ∧
  0 ≤ rapidBalance r.α r.l (r.fr*(s*s))
    (fun i => posPower r.l r.S r.T r.W r.d i *
      (rapidHigh (tiltArg r.l r.S r.T r.W (inScale r.w) (inScale r.t) (inScale r.U) r.m₁ r.m₂ i):Int))
    (r.l+575)
instance (r : Trial) : Decidable r.Fast := by unfold Trial.Fast;infer_instance

def ceilDiv (x y : Int) := -((-x)/y)
def clip (h : Int) := twice h+14*s
def rightArg (D V v z H : Int) := (H+v)^2+V*s-(max (D-z) 0)^2
def leftArgument (B U t z : Int) :=
  -(twice (gap*(near+t-z))) + U*max (twice z+B-twice t) 0
def signedC (z : Int) := z^2-s*s
def smallAmount (B l h u v : Int) :=
  let c := max (signedC l) (-(signedC l))
  ceilDiv (twice ((twice h*s*s+c*B)*(u+v))+c*(u^2+v^2)) (twice (s*s*s))
def burden (B D e h : Int) := D-e-h-ceilDiv (B^2) (four gap)
def tallAmount (B D e l h u : Int) :=
  let K := burden B D e h
  let z := max (twice (h*s*s)-min (signedC l*K) (signedC h*K)) 0
  ceilDiv (z*u) (twice (s*s*s))
def sideAmount (B D e l h u v : Int) :=
  if h ≤ s then smallAmount B l h u v else tallAmount B D e l h u
def CenterRange.percent : CenterRange → Int
  | .early => inScale 865
  | .middle => inScale 914
  | .late => inScale 971
def CenterRange.leftGap : CenterRange → Int
  | .early => inScale 5050
  | .middle | .late => gap
structure Offer where
  k : CenterRange
  w : Int
  W : Int
  X : Int
  Y : Int
  m₁ : Int
  m₂ : Int
  V : Int
  F : Int
  D : Int
def Offer.width (p : Offer) := p.w+p.W
def Offer.radius (p : Offer) := max (max (p.Y+p.m₁) (-(p.Y+p.m₁))) (max (p.X-p.m₂) (-(p.X-p.m₂)))
def Offer.t (p : Offer) := max p.X 0
def noiseInt (i : Nat) : Int := (2*10^15)*i
def quickRight (P D B V v z H : Int) :=
  let ξ := rightArg D V v z H
  if 32*s*s < ξ then clip H else
    min (clip H) (ceilDiv ((s-P)*(max D (z+s)+B)*(rapidHigh ξ:Int)) (P*s))
def quickLeft (P B U t z H : Int) :=
  if z ≤ near+t then min (clip H)
    (ceilDiv (mid*(gap+B)*(rapidHigh (leftArgument B U t z):Int)) (gap*P))
  else clip H
def Offer.quickR (p : Offer) (z h : Int) :=
  quickRight p.k.percent p.D p.width p.V p.radius z h
def Offer.quickL (p : Offer) (z h : Int) :=
  quickLeft p.k.percent p.width (p.w+p.m₂) p.t z h
def Offer.quickPrice (p : Offer) (l h : Int) :=
  max (sideAmount p.width p.D (p.Y+p.w) l h (p.quickR h h) (p.quickR (-l) h)+
       sideAmount p.width (p.k.leftGap+p.t) (p.m₂-p.X) l h (p.quickL h h) (p.quickL (-l) h)) 0
def Offer.quickSlab (p : Offer) (a b : Nat) :=
  2000000000000000*ceilDiv (bell*(rapidHigh (-((noiseInt a)^2)):Int)) s*
    p.quickPrice (noiseInt a) (noiseInt b)
def Offer.quickBill (p : Offer) (a : Nat) : List Nat → Int
  | [] => 0
  | b::rest => ((b-a:Nat):Int)*p.quickSlab a b + p.quickBill b rest
end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored.Tally
