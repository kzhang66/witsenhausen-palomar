/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Imports
public meta import Lean.Elab.Command
public meta import Mathlib.Tactic
public import WitsBenchmark.NatLit
public meta import WitsBenchmark.NatLit

@[expose] public section

/-! E.18 over a whole phase panel: a polynomial in the phase variable is one natural number.
Digits of 256 bits, 24 coefficients, scale 2^104, bias 2^124. Definitions only. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Pan
open Lean Meta Elab Term

/-- the raw literal with the value of a closed term -/
elab "lit% " t:term : term => Wits.NatLit.eval t

/-- `∑ k<n, c X^k` -/
def rep (c n : ℕ) : ℕ := (List.range n).foldl (fun a _ => a*2^256+c) 0
def repF (f : ℕ → ℕ) (n : ℕ) : ℕ := (List.range n).foldl (fun a k => a+f k*2^(256*k)) 0

def N0 : ℕ := lit% rep (2^124) 24
def one : ℕ := lit% (rep (2^124) 24+2^104)
/-- biases, test masks, test patterns, extraction masks for a scale shift `s` and high digits up to `2^t` -/
def biasF (s t : ℕ) : ℕ := repF (fun k => if k < 24 then 2^(s+124)+2^254 else 2^t+2^254) 48
def testF (s t : ℕ) : ℕ := repF (fun k => if k < 24 then 2^256-2^(s+125) else 2^256-2^(t+1)) 48
def patF : ℕ := repF (fun _ => 2^254) 48
def takeF (s : ℕ) : ℕ := repF (fun _ => 2^s*(2^125-1)) 24

/-- shift 104, high digits below `2^120`: coefficients, exponentials, squares, centred moments, row polynomials -/
def B4 : ℕ := lit% biasF 104 120
def T4 : ℕ := lit% testF 104 120
def PP : ℕ := lit% patF
def M4 : ℕ := lit% takeF 104
/-- shift 102 for a factor 4 -/
def B2 : ℕ := lit% biasF 102 120
def T2 : ℕ := lit% testF 102 120
def M2 : ℕ := lit% takeF 102
/-- shift 115 for a factor 1/2048 -/
def B15 : ℕ := lit% biasF 115 128
def T15 : ℕ := lit% testF 115 128
def M15 : ℕ := lit% takeF 115
/-- shift 120 for a factor 1/2^16 -/
def B20 : ℕ := lit% biasF 120 172
def T20 : ℕ := lit% testF 120 172
def M20 : ℕ := lit% takeF 120

/-- the same shifts with high digits up to `2^152`, for the corrections in the receiver (their size has no influence on the error) -/
def B4r : ℕ := lit% biasF 104 152
def T4r : ℕ := lit% testF 104 152
/-- shifts 104 and 102, high digits up to `2^136`, for forces, prices and the free cut -/
def B4w : ℕ := lit% biasF 104 136
def T4w : ℕ := lit% testF 104 136
def B2w : ℕ := lit% biasF 102 136
def T2w : ℕ := lit% testF 102 136
/-- constants of the moment `n`: products with `4 s` (shift 102), running sums (shift 104), product with the half-length (shift 120) -/
structure Gr where
  T2 : ℕ
  C2 : ℕ
  T4 : ℕ
  B4 : ℕ
  Tm : ℕ
  Cm : ℕ
/-- orders 0 to 8 -/
def G1 : Gr := ⟨lit% testF 102 136,lit% (N0*N0+biasF 102 136),lit% testF 104 136,lit% biasF 104 136,lit% testF 120 140,lit% (N0*N0+biasF 120 140)⟩
/-- orders 9 to 20 -/
def G2 : Gr := ⟨lit% testF 102 152,lit% (N0*N0+biasF 102 152),lit% testF 104 152,lit% biasF 104 152,lit% testF 120 156,lit% (N0*N0+biasF 120 156)⟩
/-- the product with `4 s` in step `n` belongs to the order `n+1` -/
def grades : List Gr := [G1,G1,G1,G1,G1,G1,G1,G1,G1,G2,G2,G2,G2,G2,G2,G2,G2,G2,G2,G2,G2]

universe u
section
variable {β : Sort u}
noncomputable def fc (n : ℕ) (k : ℕ → β) : β := k n
noncomputable def gd (b : Bool) (z x : β) : β := Bool.rec (motive := fun _ => β) z x b
/-- take a packed product apart: test, extract, continue; `z` when the test fails -/
noncomputable def red (T M s : ℕ) (z : β) (E : ℕ) (k : ℕ → β) : β :=
  fc E fun E => gd (Nat.beq (Nat.land E T) PP) z (fc (Nat.shiftRight (Nat.land E M) s) k)
end

def C4 : ℕ := lit% (N0*N0+B4)
def C2 : ℕ := lit% (N0*N0+B2)
noncomputable def mr {β : Sort u} (z : β) (U V : ℕ) (k : ℕ → β) : β :=
  red T4 M4 104 z (Nat.sub (Nat.add (Nat.mul U V) C4) (Nat.mul N0 (Nat.add U V))) k
def C4r : ℕ := lit% (N0*N0+B4r)
/-- `U V` with the test of the receiver -/
noncomputable def mrr {β : Sort u} (z : β) (U V : ℕ) (k : ℕ → β) : β :=
  red T4r M4 104 z (Nat.sub (Nat.add (Nat.mul U V) C4r) (Nat.mul N0 (Nat.add U V))) k
def C4w : ℕ := lit% (N0*N0+B4w)
/-- `U V` with the test of the free cut -/
noncomputable def mrw {β : Sort u} (z : β) (U V : ℕ) (k : ℕ → β) : β :=
  red T4w M4 104 z (Nat.sub (Nat.add (Nat.mul U V) C4w) (Nat.mul N0 (Nat.add U V))) k
/-- `4 U V` -/
noncomputable def mr4 {β : Sort u} (z : β) (U V : ℕ) (k : ℕ → β) : β :=
  red T2 M2 102 z (Nat.sub (Nat.add (Nat.mul U V) C2) (Nat.mul N0 (Nat.add U V))) k

/-! ### Chebyshev values -/
def CD : ℕ := lit% (2*(N0*N0)+N0*2^104+B4)
def CDD : ℕ := lit% (2*(N0*N0)+B4-2^208)
/-- `2 U V - W` -/
noncomputable def mrd {β : Sort u} (z : β) (U V W : ℕ) (k : ℕ → β) : β :=
  red T4 M4 104 z (Nat.sub (Nat.add (Nat.shiftLeft (Nat.mul U V) 1) CD)
    (Nat.add (Nat.mul N0 (Nat.shiftLeft (Nat.add U V) 1)) (Nat.shiftLeft W 104))) k
/-- the values `T_0 .. T_20` at the phase -/
noncomputable def chebs {β : Sort u} (z : β) (x : ℕ) (k : List ℕ → β) : β :=
  mrd z x x one fun t2 => mrd z x t2 x fun t3 => mrd z t2 t2 one fun t4 => mrd z t2 t3 x fun t5 =>
  mrd z t3 t3 one fun t6 => mrd z t3 t4 x fun t7 => mrd z t4 t4 one fun t8 => mrd z t4 t5 x fun t9 =>
  mrd z t5 t5 one fun t10 => mrd z t5 t6 x fun t11 => mrd z t6 t6 one fun t12 => mrd z t6 t7 x fun t13 =>
  mrd z t7 t7 one fun t14 => mrd z t7 t8 x fun t15 => mrd z t8 t8 one fun t16 => mrd z t8 t9 x fun t17 =>
  mrd z t9 t9 one fun t18 => mrd z t9 t10 x fun t19 => mrd z t10 t10 one fun t20 =>
  k [one,x,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20]

/-- positive and negative part of `∑ (c 2^104/d) U` over two lists -/
noncomputable def dotI {β : Sort u} (d : ℕ) (cs : List ℤ) : List ℕ → ℕ → ℕ → (ℕ → ℕ → β) → β :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → (ℕ → ℕ → β) → β) (fun _ P N k => k P N)
    (fun c _ ih Us P N k => List.rec (motive := fun _ => β) (k P N) (fun U Us _ =>
      Int.rec (motive := fun _ => β)
        (fun c => fc (Nat.div (Nat.shiftLeft c 104) d) fun c =>
          fc (Nat.add P (Nat.mul U c)) fun P => fc (Nat.add N (Nat.mul N0 c)) fun N => ih Us P N k)
        (fun c => fc (Nat.div (Nat.shiftLeft (Nat.succ c) 104) d) fun c =>
          fc (Nat.add P (Nat.mul N0 c)) fun P => fc (Nat.add N (Nat.mul U c)) fun N => ih Us P N k) c) Us) cs
/-- the denominator of the trial coefficients -/
def SC : ℕ := nat_lit 800000000000000000000
noncomputable def comb {β : Sort u} (z : β) (Ts : List ℕ) (P N : ℕ) (cs : List ℤ) (k : ℕ → β) : β :=
  dotI SC cs Ts P N fun P N => red T4 M4 104 z (Nat.sub (Nat.add P B4) N) k
/-- constants already in units of 2^-104 -/
noncomputable def combC {β : Sort u} (z : β) (Ts : List ℕ) (cs : List ℤ) (k : ℕ → β) : β :=
  dotI (nat_lit 20282409603651670423947251286016) cs Ts 0 0 fun P N => red T4 M4 104 z (Nat.sub (Nat.add P B4) N) k
noncomputable def combs (Ts : List ℕ) (l : List (List ℤ)) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun c _ ih => comb [] Ts 0 0 c fun U => U::ih) l

/-! ### One node -/
/-- constants of a node: Chebyshev values at `z`, `(1-z)/10+1/16`, `(1+z)/10+1/16`, all times `2^104`, and the weight times `2^80` -/
structure Nd where
  t : List ℤ
  a : ℕ
  b : ℕ
  q : ℕ
/-- `1/k!` for the exponential series, highest index first, in the form `B4+(2^104/k!) 2^104-N0 N0` -/
def expC (n : ℕ) : List ℕ := (List.range n).reverse.map fun k => B4+(2^104/Nat.factorial k)*2^104-N0*N0
def expL : List ℕ := [lit% (expC 12)[0]!,lit% (expC 12)[1]!,lit% (expC 12)[2]!,lit% (expC 12)[3]!,lit% (expC 12)[4]!,lit% (expC 12)[5]!,
  lit% (expC 12)[6]!,lit% (expC 12)[7]!,lit% (expC 12)[8]!,lit% (expC 12)[9]!,lit% (expC 12)[10]!,lit% (expC 12)[11]!]
def exp12 : ℕ := lit% (N0+2^104/Nat.factorial 12)
/-- `exp (-a)` by Horner's rule -/
noncomputable def hexp {β : Sort u} (z : β) (a : ℕ) (cs : List ℕ) : ℕ → (ℕ → β) → β :=
  List.rec (motive := fun _ => ℕ → (ℕ → β) → β) (fun h k => k h)
    (fun c _ ih h k => red T4 M4 104 z (Nat.sub (Nat.add c (Nat.mul N0 (Nat.add a h))) (Nat.mul a h)) fun h => ih h k) cs
noncomputable def sqs {β : Sort u} (z : β) (n : ℕ) : ℕ → (ℕ → β) → β :=
  Nat.rec (motive := fun _ => ℕ → (ℕ → β) → β) (fun h k => k h) (fun _ ih h k => mr z h h fun h => ih h k) n
def CA : ℕ := lit% (2*(N0*N0)+B15)
/-- `(X² + s²)/2048 - L` -/
noncomputable def arg {β : Sort u} (z : β) (L X s : ℕ) (k : ℕ → β) : β :=
  red T15 M15 115 z (Nat.sub (Nat.sub (Nat.add (Nat.add (Nat.mul X X) (Nat.mul s s)) CA)
    (Nat.mul N0 (Nat.shiftLeft (Nat.add X s) 1))) L) k
/-- add `q p ξ^n` to the running sums, `ξ = 4 s`; every order with its own test -/
noncomputable def pows (s q : ℕ) (l : List ℕ) : List Gr → ℕ → List ℕ :=
  List.rec (motive := fun _ => List Gr → ℕ → List ℕ) (fun _ _ => [])
    (fun a _ ih gs p => List.rec (motive := fun _ => List ℕ) [] (fun g gs _ => Gr.rec (motive := fun _ => List ℕ) (fun T2 C2 _ _ _ _ =>
      fc (Nat.add a (Nat.mul p q)) fun a => red T2 M2 102 [] (Nat.sub (Nat.add (Nat.mul p s) C2) (Nat.mul N0 (Nat.add p s))) fun p =>
      List.rec (motive := fun _ => List ℕ) [a] (fun h t _ => a::h::t) (ih gs p)) g) gs) l
/-- results of the nodes of a cell: the sums and the pairs `s`, `X` -/
inductive Acc | bad | ok (m : List ℕ) (sx : List (ℕ × ℕ))
noncomputable def forceL {β : Sort u} (z : β) (l : List ℕ) (k : List ℕ → β) : β :=
  List.rec (motive := fun _ => β) z (fun h t _ => k (h::t)) l
def BX : ℕ := lit% (B4+N0*2^101)
noncomputable def site {β : Sort u} (z : β) (V : List ℕ) (p0 p1 : ℕ) (n : Nd) (k : ℕ → ℕ → β) : β :=
  Nd.rec (motive := fun _ => β) (fun t a b _ =>
    combC z V t fun s => red T4 M4 104 z (Nat.sub (Nat.add (Nat.add (Nat.mul p0 a) (Nat.mul p1 b)) BX)
      (Nat.add (Nat.mul N0 (Nat.add a b)) (Nat.shiftLeft (Nat.add p0 p1) 100))) fun X => k s X) n
noncomputable def nodes (V : List ℕ) (p0 p1 L : ℕ) (l : List Nd) : List ℕ → List (ℕ × ℕ) → Acc :=
  List.rec (motive := fun _ => List ℕ → List (ℕ × ℕ) → Acc) (fun m r => .ok m r)
    (fun n _ ih m r => site .bad V p0 p1 n fun s X => arg .bad L X s fun a => hexp .bad a expL exp12 fun h => sqs .bad 10 h fun e =>
      forceL .bad (pows s (Nd.rec (motive := fun _ => ℕ) (fun _ _ _ q => q) n) m grades e) fun m => ih m ((s,X)::r)) l
end Pan
