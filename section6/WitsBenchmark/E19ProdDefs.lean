/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.FinSite_T_M
public import WitsBenchmark.FinBulk

@[expose] public section

/-! Integer tests for the four side conditions of the final box test, all computed from the table of a
window: site masses at any time, distance of the offset from a cut, slope of the profiles at the cuts,
row weights. Only definitions. -/
namespace W19
set_option autoImplicit false

/-- The interval of a pack, without its polynomial. -/
def Q.flat (A : Q) : Q := ⟨A.a,0,0,0,0,A.dev⟩
/-- `W` is an interval that contains the interval of `A`. -/
def Q.inside (A W : Q) : Bool :=
  decide (W.b = 0) && decide (W.c = 0) && Nat.ble ((A.a-W.a).natAbs+A.dev) W.r

/-- `∑ c_q T'_q(v)`: `A`, `B` are `T_q`, `T_{q+1}` and `D`, `E` their derivatives. -/
def Shape.slope (S : Shape) (v : Q) : List Q → Q → Q → Q → Q → Q → Q
  | [],_,_,_,_,o => o
  | c::l,A,B,D,E,o => A.force fun A => B.force fun B => D.force fun D => E.force fun E =>
      (o.add (S.mul c D)).force fun o =>
      S.slope v l B (S.tidy (((S.mul v B).times 2).sub A)) E (S.tidy (((B.add (S.mul v E)).times 2).sub D)) o

/-- Slope of the profile at the node `N` displaced by `m`. -/
def Geo.slope (S : Shape) (G : Geo) (N : Node) (m : Q) : Q :=
  (G.arg S N m).force fun v => (S.mul (S.slope v G.coef unitQ v zeroQ unitQ zeroQ) G.ginv).times 2
/-- At most `0.06`. -/
def slopeTest (A : Q) : Bool := A.force fun A => Nat.ble (100*A.mag) (6*ONE)
/-- Logarithm of the prior at the node. -/
def Geo.logN (S : Shape) (G : Geo) (N : Node) : Q := (G.mix S N).force fun m => S.tidy (S.logW (G.pos S N m))
/-- Node mass times `exp(-ci)`, without the normal constant; `x` is the pack of the logarithm. -/
def Geo.massAt (S : Shape) (G : Geo) (N : Node) (x : Q) (ci : ℤ) : Q :=
  S.mul (G.weight S N) (S.gexp (x.sub ⟨ci*2^56,0,0,0,0,0⟩))
def Geo.mass (S : Shape) (G : Geo) (N : Node) (ci : ℤ) : Q := G.massAt S N (G.logN S N) ci
/-- The nearest integer of `a/2^56`, kept between `-64` and `64`. -/
def ciOf (a : ℤ) : ℤ := seqZ ((2*a+2^56)/2^57) fun c =>
  bif decide (c ≤ -64) then -64 else bif decide (64 ≤ c) then 64 else c
/-- The mass `m`, with deviation `d`, both at scale `2^B`, contains the normal constant times `exp(ci)` times
every nonnegative number in the interval of `A`. -/
def massFit (B : ℕ) (A : Q) (ci m d : ℤ) : Bool :=
  decide (0 ≤ m) &&
    decide ((m-d)*2^178 ≤ (unitN-1)*(((A.a-A.dev).toNat:ℕ):ℤ)*((expI (ci*2^56)).lo:ℤ)*2^B) &&
    decide ((unitN+1)*(A.a+A.dev)*((expI (ci*2^56)).hi:ℤ)*2^B ≤ (m+d)*2^178)
/-- The stored masses `m k`, `d k` of the nodes `k`, `k+1`, ... are right. -/
def Geo.massTest (S : Shape) (G : Geo) (B : ℕ) (m d : ℕ → ℤ) : ℕ → List Node → Bool
  | _,[] => true
  | k,N::l => ((G.logN S N).force fun x => seqZ (ciOf x.a) fun c =>
      (G.massAt S N x c).force fun A => massFit B A c (m k) (d k)) && G.massTest S B m d (k+1) l

/-- `wlo/2^36 ≤ exp(-x^2/50)/(5 sqrt(2 pi))/(lam/D) ≤ whi/2^36` for every `x` in the interval of `A`,
with `D = 2^132*5^12`. -/
def weightTest (A : Q) (lam wlo whi : ℕ) : Bool :=
  seqN A.a.natAbs fun n => seqN A.dev fun d =>
  seqN ((n+d)*(n+d)/(50*2^56)+1) fun e₁ => seqN ((n-d)*(n-d)/(50*2^56)) fun e₀ =>
  Nat.ble e₁ (2^62) && Nat.blt 0 lam &&
    decide ((wlo:ℤ)*lam*(5*2^86) ≤ (unitN-1)*((expI (-(e₁:ℤ))).lo:ℤ)*(2^132*5^12)) &&
    decide ((unitN+1)*((expI (-(e₀:ℤ))).hi:ℤ)*(2^132*5^12) ≤ (whi:ℤ)*lam*(5*2^86))

namespace Table
variable (T : Table) (P : Panel)
/-- Pack of the displaced left end of cell `k+1`. -/
def placeS (S : Shape) (Ts : List Q) (k : ℕ) : Q := (S.curve Ts (nums (T.cutOf (k+1)))).add (T.vel S (k+1))
/-- Pack of the offset minus that end. -/
def restS (S : Shape) (Ts : List Q) (k : ℕ) : Q :=
  ((T.axis S T.n T.wide).add ⟨T.mid,0,0,0,0,1⟩).sub (T.placeS S Ts k)
def placeQ (k : ℕ) : Q := T.placeS P.S (T.chebs P.S) k
def restQ (k : ℕ) : Q := T.restS P.S (T.chebs P.S) k
/-- Pack of the mass of site `(i,k)` times `exp(-ci)`, at the marks of the time of the site. -/
def massQ (i k : ℕ) (ci : ℤ) : Q :=
  (T.geo P.S (T.chebs P.S) i).mass P.S (T.nodes.getD k ⟨0,0,0,0⟩) ci

/-- **Test of cell `i`**: the stored site masses (scale `2^B`) and the slope at the interior ends of the cell. -/
def sideOK (B i : ℕ) (m d : ℕ → ℤ) : Bool :=
  forceL (T.chebs P.S) fun Ts => T.geoK P.S Ts i fun G =>
    P.S.invOK G.gap && ((G.gap.add G.d1).sub G.d0).force (fun g => decide ((g.dev:ℤ) < g.a)) &&
    (Nat.beq i 0 || slopeTest (G.slope P.S loNode G.d0)) &&
    (Nat.beq i T.m || slopeTest (G.slope P.S hiNode G.d1)) && G.massTest P.S B m d 0 T.nodes
/-- **Test of the cuts**: the bounds of the row weight of every column. -/
def cutsOK (lam wlo whi : ℕ → ℕ) : Bool :=
  forceL (T.chebs P.S) fun Ts => (List.range T.n).all fun c =>
    (T.placeS P.S Ts (T.sel.getD c 0)).force fun A => weightTest A (lam c) (wlo c) (whi c)
end Table
end W19
