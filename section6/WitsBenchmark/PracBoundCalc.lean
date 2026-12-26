/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP85TallyTrialBins_M

@[expose] public section

namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000

instance : Add Q := ⟨plusQ⟩
instance : Mul Q := ⟨mulQ⟩
instance : Neg Q := ⟨negQ⟩
instance : Sub Q := ⟨fun x y => plusQ x (negQ y)⟩

def dbl (q : Q) := q+q
def sqr (q : Q) := q*q

structure Data where
  left : Nat
  right : Nat
  ell : Nat
  tilt : Nat
  mix : Nat
  base : Nat
  pol : P
  expMid : Nat
  expTop : Nat

def S : Nat := 2000000
def val (v : Nat) := divideQ (constQ (Int.ofNat v)) 999999
def delta (v : Data) : P :=
  [Int.ofNat (v.left+v.right), Int.ofNat (v.right-v.left)]
def arg (v : Data) := divideQ (polyQ (delta v)) (S-1)
def marker (v : Data) := divideQ (proxy v.pol) (10^38-1)
def mid (v : Data) := divideQ (constQ (Int.ofNat (v.left+v.right))) (S-1)
def wide (n : Nat) := divideQ (constQ (Int.ofNat n)) (10^9-1)
def unity := constQ 1

def coeff0 (p c a b : Q) := c*(a*sqr p-dbl (b*p))-sqr (b-a*p)
def coeff1 (p c a b g h : Q) :=
  c*(g*sqr p-dbl (h*p))-dbl ((b-a*p)*(h-g*p))
def coeff2 (p g h : Q) := sqr (h-g*p)
def offset (v : Data) (rev : Bool) := if rev then scale (-1) (delta v) else delta v
def unitGap (v : Data) := unity+sqr (mid v)-sqr (arg v)
def total (v : Data) (rev : Bool) (c a b g h demand : Q) :=
  let p := marker v
  let w := offset v rev
  let m := moment (coeff0 p c a b) [] 0
  let n := moment (coeff1 p c a b g h) w (S-1)
  let r := moment (coeff2 p g h) (scale 2 w) (S-1)
  (m+n+demand)*unitGap v - r*wide v.expMid

def curveSum (v : Data) (rho src : Nat) :=
  let d := arg v
  let t := val v.tilt
  let l := val v.ell
  let c := val v.base
  let A := divideQ (sqr varZ-unity) 1 + t*varZ
  let b := varZ+t
  total v true c A b l (-(l*d)) (c*(unity+l*(sqr d-val rho)-val 80000*t*(val src-d)-val 31600))

def shiftSum (v : Data) (rho : Nat) (goal : Q) :=
  let d := arg v
  let t := val v.tilt
  let l := val v.ell
  let m := val v.mix
  let c := val v.base
  let k := unity-m
  let r := d*m*(varZ-d)
  let A := d*(l-t*varZ)
  let b := -(t*d)
  let H := sqr d*(val 1040000*d*(unity+m)-l*val rho-val 80000*goal)-d*k*val rho
  total v false (d*c) A b (k+r) (d*(unity+r)) (c*H)

end Wits.Gaussian.Local.Low.Probe
