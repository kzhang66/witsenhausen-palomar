/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBoundCalc

@[expose] public section

namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000

def raw (D : P) (s : Nat) : B → Nat → P → P → P
  | [],_,_,_ => []
  | p::ps,n,u,v =>
    plus (scale (Int.ofNat (s^ps.length)) (times p u))
      (raw D s ps (n+1) v (plus (times D v) (scale (Int.ofNat ((n+1)*s*s)) u)))

def fastMoment (x : Q) (a : P) (s : Nat) : Q :=
  ⟨[raw a (s+1) x.num 0 [1] a],den x*(s+1)^(x.num.length-1)-1⟩

def fastTotal (v : Data) (rev : Bool) (c a b g h demand : Q) :=
  let p := marker v
  let w := offset v rev
  let m := fastMoment (coeff0 p c a b) [] 0
  let n := fastMoment (coeff1 p c a b g h) w (S-1)
  let r := fastMoment (coeff2 p g h) (scale 2 w) (S-1)
  (m+n+demand)*unitGap v - r*wide v.expMid

def fastCurve (v : Data) (rho src : Nat) :=
  let d := arg v
  let t := val v.tilt
  let l := val v.ell
  let c := val v.base
  let A := divideQ (sqr varZ-unity) 1 + t*varZ
  let b := varZ+t
  fastTotal v true c A b l (-(l*d)) (c*(unity+l*(sqr d-val rho)-val 80000*t*(val src-d)-val 31600))

def fastShift (v : Data) (rho : Nat) (goal : Q) :=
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
  fastTotal v false (d*c) A b (k+r) (d*(unity+r)) (c*H)

end Wits.Gaussian.Local.Low.Probe
