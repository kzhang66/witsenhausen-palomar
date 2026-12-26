/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeQuadPower
public import WitsBenchmark.V14BridgeQuadLine_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
def width (p : Line) := |p.b| + p.r
def safe (p : Line) : Bool := decide (width p ≤ S ∧ 0 < lower (-p.a))
def tangent (p : Line) : Line := ⟨S,p.b,p.r+width p*width p/S+1⟩
def expo (p : Line) := times (centerExp p.a) (tangent p)
def P (s : Bool) (x : Line) :=
  let t := times (plus x (K (if s then -40000000000000 else -32000000000000))) (K 100000000000)
  let w := if s then
    plus (K (-27759947997)) (times t (plus (K 278618445061) (times t
      (plus (K 22889991007) (times t (plus (K 507846651) (times t (K (-601352273)))))))))
    else plus (K (-21463651047)) (times t (plus (K 291668975363) (times t
      (plus (K 21273278342) (times t (plus (K 107778802) (times t (K (-536069855)))))))))
  widen w (10^17)
def rhoArg (s : Bool) (x : Line) :=
  plus (K (if s then 32000000000000 else 20000000000000)) (times (K (-20000000000)) (times x x))
def zone (s f : Bool) : ℤ :=
  if s then (if f then 8391000000000 else 2391000000000) else 8690000000000
def tilt (w : Line) (z : ℤ) :=
  times w (plus (K z) (times (K (-500000000000)) w))
def number (w : Line) (z : ℤ) :=
  times w (expo (tilt w z))
def slopeSq (w : Line) (z : ℤ) :=
  let d := times (plus (K 1000000000000) (times w (plus (K z) (neg w)))) (expo (tilt w z))
  times d d

inductive Col where
  | lo | hi | sq | n | g | n' | g'
  deriving DecidableEq
instance : Fintype Col := ⟨⟨(([Col.lo,Col.hi,Col.sq,Col.n,Col.g,Col.n',Col.g'] : List Col) : Multiset Col),by decide⟩,fun x => by cases x <;> decide⟩
open Col
def cap (s : Bool) : Col → ℤ
  | lo => if s then 422000000 else 265000000
  | hi => if s then -269000000 else -229000000
  | .sq => if s then 290361600 else 476000000
  | n => if s then 440000000 else 4890000000
  | g => if s then 1016064000000 else 1440000000000
  | n' => if s then 2551000000 else 4890000000
  | g' => if s then 1205604000000 else 1440000000000
def entry (s : Bool) (w : Line) : Col → Line
  | lo => neg w
  | hi => w
  | .sq => times w w
  | n => number w (zone s false)
  | g => slopeSq w (zone s false)
  | n' => number w (zone s true)
  | g' => slopeSq w (zone s true)
def integrand (s : Bool) (j : Col) (x : Line) :=
  times (expo (rhoArg s x)) (plus (entry s (P s x) j) (K (-(cap s j))))
def guard (s : Bool) (x : Line) :=
  safe (rhoArg s x) && safe (tilt (P s x) (zone s false)) && safe (tilt (P s x) (zone s true))
def point (l w : ℕ) : Line := ⟨(2*(l:ℤ)+w)*(5*10^17),(w:ℤ)*(5*10^17),0⟩
def inner (q : Line) (w : ℕ) := (w:ℤ)*(q.a+q.r)
def loose (q : Line) (w : ℕ) := (w:ℤ)*max 0 (q.a+width q)
def check (s : Bool) (l : ℕ) : List ℕ → Bool
  | [] => true
  | w::ws => guard s (point l w) && check s (l+w) ws
def cost (s : Bool) (j : Col) (l : ℕ) : List ℕ → ℤ
  | [] => 0
  | w::ws => inner (integrand s j (point l w)) w + cost s j (l+w) ws
def L (s : Bool) : ℕ := if s then 40369840 else 31972092
def A (s : Bool) : ℕ := if s then 40373490 else 31972102
def B (s : Bool) : ℕ := if s then 49400000 else 40369840
def R (s : Bool) : ℕ := if s then 49400000 else 40373490
def widths (s : Bool) : List ℕ :=
  if s then [16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 8000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 8000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 16000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 50510] 
  else [16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 16000, 8000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 32000, 8000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 40000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 64000, 16000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 96000, 93738]
def total (s : Bool) (j : Col) :=
  loose (integrand s j (point (L s) (A s-L s))) (A s-L s) +
  cost s j (A s) (widths s) +
  loose (integrand s j (point (B s) (R s-B s))) (R s-B s)
def valid (s : Bool) := guard s (point (L s) (A s-L s)) &&
  check s (A s) (widths s) && guard s (point (B s) (R s-B s))
end Wits.Gaussian.V14.CheckedQuad
