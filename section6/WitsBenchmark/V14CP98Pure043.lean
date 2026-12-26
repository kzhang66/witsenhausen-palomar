/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP98Pure042

@[expose] public section

/- V14FitLaneShelf -/
section

namespace Wits.Gaussian.V14.FitPath.Affine.Mix
set_option Elab.async false

structure Shape where
  a : Nat
  d : Nat
  leftP : Nat
  leftQ : Nat
  rightP : Nat
  rightQ : Nat

def ca (z : Shape) (f : Nat) := if z.a = z.d then 1 else z.d-f
def cb (z : Shape) (f : Nat) := f-z.a
def cd (z : Shape) (f : Nat) := ca z f + cb z f
def rounded (z : Shape) : Nat := if z.a=z.d then 0 else 1

def look (x s : Nat) := (x % Lane.modulus) >>> (64*s)
def blend (z : Shape) (v : Bool) (f s : Nat) :=
  ca z f * look (if v then z.leftQ else z.leftP) s +
  cb z f * look (if v then z.rightQ else z.rightP) s

def respite (s skip : Nat) := skip + ((360000000000*Lane.ones) <<< (64*(1201-s)))
def receipt (s t skip : Nat) (q : Bool) :=
  (if q then cacheOwn t else coarsePage t) + look (funds false) (s-90) + respite s skip
def demand (z : Shape) (b : Bool) (s t c : Nat) :=
  funds false + lossWord b s t + look (funds b) (s-90) +
    (charge c b+rounded z)*Lane.ones

def due (z : Shape) (b v q : Bool) (s t c : Nat) :=
  demand z b s t c +
    (if q then bias*Lane.ones + cacheRev t
      else 3*bias*Lane.ones + (if v then tollWord s else 0))

def rowTest (z : Shape) (b v q : Bool) (s t c skip : Nat) :=
  Lane.order (blend z v (effective c b) s + cd z (effective c b)*receipt s t skip q)
    (cd z (effective c b)*due z b v q s t c)

def suite (z : Shape) (b : Bool) (s t c skip : Nat) :=
  Lane.limit skip 360000000000 &&
  decide (z.a ≤ effective c b ∧ effective c b ≤ z.d ∧ z.d-z.a ≤ 6000000) &&
  rowTest z b false false s t c skip &&
  rowTest z b true false s t c skip &&
  rowTest z b true true s t c skip

end Wits.Gaussian.V14.FitPath.Affine.Mix
end
