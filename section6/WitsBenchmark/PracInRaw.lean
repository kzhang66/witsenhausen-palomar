/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRiseRaw

@[expose] public section

namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800

open Rise
structure Tune where
  eta : Int
  k : Int
  u : Int
deriving Repr

structure Region where
  jump : Int
  q : Int
  lo : Int
  hi : Int
deriving Repr

def amp : Int := 32000 * 1000^6
def total : Int := amp * 10^10 * 10^8
def pdfArg (i : Int) := 390625*i^2
def downPdf (i : Int) :=
  3989400000*Rise.P (-(pdfArg i))^16 / (Rise.Q (-(pdfArg i)))^16
def upPdf (i : Int) :=
  1+3989500000*Rise.Q (pdfArg i)^16 / Rise.P (pdfArg i)^16

def a2 (n : Int) := n^2+1000000
def a3 (n : Int) := n^3+3000000*n
def a4 (n : Int) := n^4+3000000000000

def y0 (k u n : Int) := (k*1000+u*n)*n
def y1 (k u n : Int) := k*1000+3*u*n
def y2 (k u : Int) := 400*k+4000*u
def y3 (u : Int) := 1200*u
def dTwo (k u m n : Int) :=
  y2 k u*1000^3 + 2*m*y1 k u n*1000^2 + a2 m*y0 k u n
def dThree (k u m n : Int) :=
  y3 u*1000^4 + 3*m*y2 k u*1000^3 + 3*a2 m*y1 k u n*1000^2 + a3 m*y0 k u n
def p0 (k u z : Int) := -z*(5000+z)*(1000*k-u*z)
def p1 (k u z : Int) := -5000000*k + (10*u-2*k)*1000*z + 3*u*z^2

def polyA (s k u z : Int) :=
  let m := (s.natAbs:Int)+50
  let n := (z.natAbs:Int)+25
  16000*1000^4*(s^2-1000^2)-6400*1000^2*p0 k u z
    - 5*(a4 m*1000^2 + dTwo k u m n*1000)

def polyB (s t e k u z g : Int) :=
  let m := (s.natAbs:Int)+50
  let n := (z.natAbs:Int)+25
  e*6400*(-5*1000^3*(2*1000^2*s+t*(s^2-1000^2))+
    p1 k u z*1000^3-(s+g)*p0 k u z*1000) -
    (30*a3 m*1000^3+6*a4 m*1000^2+5*(dThree k u m n+g*dTwo k u m n))

def baseA (h z : Int) := 32000*1000^4*h*z-5*(h.natAbs:Int)*a3 ((z.natAbs:Int)+25)*1000^2
def baseB (e h z : Int) := -64000*e*1000^5*h-10*(h.natAbs:Int)*a2 ((z.natAbs:Int)+25)*1000^3
def weigh (a b c : Int) := min (a*c) (b*c)
def quad (a b l : Int) :=
  if 0 < a ∧ b < 0 ∧ -b*10000 ≤ 2*a*l then (-b^2*100000000) / (4*a)
  else min 0 (a*l^2+b*l*10000)

def bound (c : Tune) (g i j e k u l : Int) :=
  let m := i-j
  let s := m*25
  let z := i*25
  let A := weigh (downPdf m) (upPdf m) (polyA s k u z) +
    weigh (downPdf i) (upPdf i) (baseA c.eta z)
  let B := weigh (downPdf m) (upPdf m) (polyB s (j*25) e k u z g) +
    weigh (downPdf i) (upPdf i) (baseB e c.eta z)
  quad A B l

def logisticArg (g i : Int) := g*(25*min i 0+1720)*5000
def rear (b : Region) (i : Int) :=
  let v := logisticArg b.jump i
  if i < -68 then 180000-500*i
  else 1+10000*b.jump*Rise.Q v^4 / (1000*Rise.Q v^4 + b.q*Rise.P v^4)

def lead (A : List Int) (i : Int) :=
  if i < 128 then A[(i+1).toNat]?.getD 0 else 180000+500*(i+1)
def patch (i : Int) := decide (-200 ≤ i ∧ i < 0)
def knotCost (b : Region) (c : Tune) (i j a h w : Int) :=
  min (bound c b.jump a j 1 0 0 h)
      (bound c b.jump a j (-1) (if patch i then c.k else 0) (if patch i then c.u else 0) w)
def area (A : List Int) (b : Region) (c : Tune) (j : Nat) (n : Nat) :=
  let i := (Int.ofNat n)-280
  let h := lead A i
  let w := rear b i
  knotCost b c i (Int.ofNat j) i h w + knotCost b c i (Int.ofNat j) (i+1) h w

def regionSum (A : List Int) (b : Region) (c : Tune) (j : Nat) (n : Nat) :=
  ((List.range n).map (area A b c j)).sum

def valid (A : List Int) (b : Region) (c : Tune) (j : Nat) (v : Int) :=
  decide (-700 ≤ c.eta ∧ c.eta ≤ 700 ∧ 0 ≤ c.k ∧ 0 ≤ c.u ∧
    (v + 1 - 10000)*800*total ≤ 100000*regionSum A b c j 560 +
      64*min (b.lo*c.eta) (b.hi*c.eta)*total)

end Wits.Gaussian.Local.Low.Incoming
