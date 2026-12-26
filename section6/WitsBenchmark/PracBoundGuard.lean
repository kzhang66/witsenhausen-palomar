/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBoundFast

@[expose] public section

namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000

def line (v : Data) (mode src : Nat) : Q :=
  match mode with
  | 1 => divideQ (constQ 50*arg v) 8
  | 2 => constQ 3
  | 3 => constQ 5*arg v
  | _ => val src

def trial (v : Data) (mode rho src : Nat) : Bool :=
  if mode = 0 then pos (fastCurve v rho src)
  else pos (fastShift v rho (line v mode src))

def trials (v : Data) (mode : Nat) : Bool :=
  trial v mode 220000 4550000 && trial v mode 200000 4950000 && trial v mode 160000 5450000

def powerTest (a b u : Nat) : Bool :=
  let j := 96*b^4+96*a*b^3+48*a^2*b^2+16*a^3*b+5*a^4
  decide (0 < b ∧ a ≤ b ∧ 10^9*j^64 ≤ u*(96*b^4)^64)

def cguard (v : Data) (d : Q) :=
  let h := val 700000*val v.ell
  pos (h*(val 1350000-divideQ (sqr d) 1)-val 500000-
    divideQ (sqr (val v.tilt-h*d)) 1-val v.base)

def sguard (v : Data) :=
  let r := val v.ell-val v.tilt*val v.right-val v.base
  pos r && pos (val v.left*r-val 370000*(val v.mix*wide v.expTop-val v.tilt))

def dataOk (v : Data) (mode : Nat) :=
  decide (v.left < v.right ∧ 0 < v.ell ∧ 0 < v.base ∧
    4*v.right^2 < 4000000000000+(v.left+v.right)^2) &&
  powerTest ((v.left+v.right)^2) (64*4000000000000) v.expMid &&
  (if mode = 0 then cguard v (val v.left) && cguard v (val v.right)
    else decide (0 < v.left ∧ v.mix ≤ 1000000 ∧ v.tilt ≤ 1000000) &&
      powerTest (v.right^2) (128*1000000000000) v.expTop && sguard v)

def certified (v : Data) (mode : Nat) := dataOk v mode && trials v mode

end Wits.Gaussian.Local.Low.Probe
