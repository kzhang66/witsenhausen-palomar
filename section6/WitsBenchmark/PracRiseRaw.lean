/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracDet_M

@[expose] public section

namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800

def den : Int := 5000000000
def P (x : Int) : Int :=
  let h := 4*den
  15120*h^5 + 8400*h^4*x + 2100*h^3*x^2 + 300*h^2*x^3 + 25*h*x^4 + x^5

def Q (x : Int) : Int :=
  let h := 4*den
  15120*h^5 - 6720*h^4*x + 1260*h^3*x^2 - 120*h^2*x^3 + 5*h*x^4

def scale : Int := 1000000000

def roundTop (m d x : Int) : Int :=
  if m < 0 then - ((-m*scale*(max 0 (P x))^4) / (d*(Q x)^4))
  else - ((-m*scale*(Q (-x))^4) / (d*(P (-x))^4))

def arg (z _c w : Int) := 50*w*z-25*w^2

def liftArg (z c l x : Int) := arg z c x + 50*l*(x-c) - den

def peak (z c l a : Int) := liftArg z c l (max a (z+l))

def ray (z c l a b : Int) := roundTop 10000 l (peak z c l a-b)
def capR (z c w i j : Int) :=
  max (roundTop (-c) 10000 (-j)) (roundTop (w-c) 10000 (arg z c w-(if w < c then j else i)))

structure Band where
  base : Int
  k : Int
  l : Int
  j : Int
deriving Repr

structure Attempt where
  z : Int
  c : Int
  allL : Int
  farL : Int
deriving Repr

def spot (n : Nat) : Int := 500*Int.ofNat n
def offset (u : Band) (s : Int) := s*(2*u.base+s)
def roof (u : Band) (s : Int) := max 600 (1+(10000*s)/u.k)

def sumCell (u : Band) (w : Attempt) (n : Nat) :=
  let i := offset u (spot n)
  let s := spot (n+1)
  let d := roof u s
  let allR := ray w.z w.c w.allL 0 i
  if u.l ≤ s ∨ (w.c ≤ d ∧ 100000000 < (d-w.c)*(d-w.z)) then allR
  else
    let localR := capR w.z w.c d i (offset u s)
    if u.j ≤ s then max localR (ray w.z w.c w.farL 34000 i)
    else localR

def sumTop (u : Band) (w : Attempt) (n : Nat) :=
  ((List.range n).map (sumCell u w)).sum

def accept (u : Band) (w : Attempt) :=
  decide (600 ≤ w.c ∧ 0 < w.allL ∧ 0 < w.farL ∧ -40000 ≤ w.z ∧ w.z ≤ 40000 ∧
    peak w.z w.c w.allL 0 ≤ 12*den ∧ peak w.z w.c w.farL 34000 ≤ 12*den ∧
    sumTop u w 180 + 40*ray w.z w.c w.allL 0 (offset u 90000) ≤ 0)

end Wits.Gaussian.Local.Low.Rise
