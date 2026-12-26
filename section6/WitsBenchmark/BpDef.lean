/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Imports
public meta import Lean.Elab.Command
public meta import Mathlib.Tactic
public import WitsBenchmark.NatLit
public meta import WitsBenchmark.NatLit

@[expose] public section

/-! Packed evaluator of the local thirteen-cell rows at one phase. Only natural numbers inside the loops. Definitions only.
Signals and coordinates are shifted by 64, lattice points by 64*135 = 8640. Scale `2^224`, vectors of 52 digits of 512 bits,
digit `r` of a table entry is `gauss (j/135) (j/135)^r/r!`, digit `51-r` of a node vector is `d^r`. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Bp
open Lean Meta Elab Term
/-- the raw literal with the value of a closed term -/
elab "lit% " t:term : term => Wits.NatLit.eval t

def rep (c n : ℕ) : ℕ := (List.range n).foldl (fun a _ => a*2^512+c) 0
def one : ℕ := lit% 2^224
def two : ℕ := lit% 2^232
def m1 : ℕ := lit% 2^512-1
/-- digits 51 and 103 -/
def mD : ℕ := lit% (2^512-1)*2^(512*51)+(2^512-1)*2^(512*103)
def mP : ℕ := lit% rep (2^512-2^224) 52
/-- the upper 108 bits of the first 32 digits of the table -/
def mT : ℕ := lit% rep (2^224-2^116) 32
/-- the two fields of the row sums -/
def mA : ℕ := lit% rep (2^232-2^96) 32
def mB : ℕ := lit% rep (2^512-2^328) 32

universe u
section
variable {β : Sort u}
noncomputable def seqN (n : ℕ) (k : ℕ → β) : β := Nat.rec (motive := fun _ => β) (k (nat_lit 0)) (fun m _ => k (Nat.succ m)) n
end
/-- digit 51 of a product -/
noncomputable def dot (T D : ℕ) : ℕ := Nat.land (Nat.shiftRight (Nat.mul T D) (nat_lit 26112)) m1
/-- product at scale `2^224` -/
noncomputable def mu (a b : ℕ) : ℕ := Nat.shiftRight (Nat.mul a b) (nat_lit 224)

/-! ### Table -/
noncomputable def tvec (n j : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => nat_lit 0)
    (fun _ ih p d => Nat.add p (Nat.shiftLeft (ih (Nat.div (Nat.mul p j) (Nat.add d (nat_lit 135))) (Nat.add d (nat_lit 135))) (nat_lit 512))) n
def F0 : ℕ := lit% (1106135170572500695891942218396651242823468309379380347383926950216250597869443342636461845530322797379299938479018464551288855599*2^264)/2^430
def G0 : ℕ := lit% (List.range 40).foldl (fun a k => 2^264-a/((40-k)*36450)) (2^264)
def G1 : ℕ := lit% (List.range 40).foldl (fun a k => 2^264-a/((40-k)*18225)) (2^264)
/-- the table in decreasing order of `j` -/
noncomputable def tabR (n : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List ℕ → List ℕ) (fun _ _ _ acc => acc)
    (fun _ ih j f r acc => seqN (tvec (nat_lit 52) j (Nat.shiftRight f (nat_lit 40)) (nat_lit 0)) fun T =>
      seqN (Nat.shiftRight (Nat.mul f r) (nat_lit 264)) fun f => seqN (Nat.shiftRight (Nat.mul r G1) (nat_lit 264)) fun r =>
      ih (Nat.succ j) f r (List.cons T acc)) n
noncomputable def revL (l : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun a => a) (fun h _ ih a => ih (List.cons h a)) l
noncomputable def table : List ℕ := revL (tabR (nat_lit 2350) (nat_lit 0) F0 G0 List.nil) List.nil
noncomputable def dropL (l : List ℕ) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => List.nil)
    (fun a t ih n => Nat.rec (motive := fun _ => List ℕ) (List.cons a t) (fun m _ => ih m) n) l

/-! ### Points of a cell -/
/-- `d^r` for `r<n`, highest digit first -/
noncomputable def dvec (n d : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun _ ih p acc => ih (mu p d) (Nat.add (Nat.shiftLeft acc (nat_lit 512)) p)) n
/-- `exp (-a)`, `a ≤ 51`: forty terms at `a/256`, eight squares -/
noncomputable def expo (a : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (Nat.rec (motive := fun _ => ℕ) one
      (fun m ih => Nat.sub one (Nat.div (mu ih (Nat.shiftRight a (nat_lit 8))) (Nat.sub (nat_lit 40) m))) (nat_lit 40))
    (fun _ ih => mu ih ih) (nat_lit 8)
def Cp : ℕ := lit% (List.range 13).foldl (fun a k => a+2^224/(2^(2*k)*Nat.factorial (2*k))*2^(512*(4*k))) 0
def Cm : ℕ := lit% (List.range 13).foldl (fun a k => a+2^224/(2^(2*k+1)*Nat.factorial (2*k+1))*2^(512*(4*k+2))) 0
/-- `exp (-d²/2)` from the vector of `d` -/
noncomputable def bex (D : ℕ) : ℕ := Nat.shiftRight (Nat.sub (dot Cp D) (dot Cm D)) (nat_lit 224)
inductive Pt | mk (x u DL DR : ℕ)
inductive Pts | nil | cons (x u DL DR : ℕ) (t : Pts)
noncomputable def dotL (l : List ℕ) : List ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => nat_lit 0)
    (fun a _ ih m => List.rec (motive := fun _ => ℕ) (nat_lit 0) (fun b t _ => Nat.add (ih t) (Nat.mul a b)) m) l
noncomputable def sumL (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) (nat_lit 0) (fun a _ ih => Nat.add ih a) l
noncomputable def hd (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) (nat_lit 0) (fun a _ _ => a) l
noncomputable def tl (l : List ℕ) : List ℕ := List.rec (motive := fun _ => List ℕ) List.nil (fun _ t _ => t) l
def K1 : ℕ := lit% (11*64*128+64)*2^448
/-- `C`: coefficients plus 64, `Z`: values of the Chebyshev polynomials plus 128. The sum of the products plus 64 -/
noncomputable def sig (C Z : List ℕ) : ℕ := Nat.shiftRight (Nat.sub (Nat.add (dotL C Z) K1)
  (Nat.add (Nat.shiftLeft (sumL C) (nat_lit 231)) (Nat.shiftLeft (sumL Z) (nat_lit 230)))) (nat_lit 224)
noncomputable def coor (c0 c1 : ℕ) (Z : List ℕ) : ℕ := Nat.shiftRight (Nat.sub (Nat.add (Nat.mul c1 (hd (tl Z)))
  (Nat.mul c0 (Nat.sub two (hd (tl Z))))) (Nat.mul (nat_lit 127) (Nat.shiftLeft (Nat.add c0 c1) (nat_lit 224)))) (nat_lit 225)
noncomputable def lat (k : ℕ) : ℕ := Nat.div (Nat.shiftLeft k (nat_lit 224)) (nat_lit 135)
/-- `kl`, `kr`: lattice points left and right of the cell; the value is empty when a point is outside -/
noncomputable def points (C : List ℕ) (c0 c1 kl kr : ℕ) (Zs : List (List ℕ)) : Pts :=
  List.rec (motive := fun _ => Pts) Pts.nil (fun Z _ ih => seqN (sig C Z) fun u =>
    Bool.rec (motive := fun _ => Pts) Pts.nil (Bool.rec (motive := fun _ => Pts) Pts.nil
      (seqN (coor c0 c1 Z) fun x => seqN (dvec (nat_lit 52) (Nat.sub u (lat kl)) one (nat_lit 0)) fun DL =>
        seqN (dvec (nat_lit 52) (Nat.sub (lat kr) u) one (nat_lit 0)) fun DR => Pts.cons x u DL DR ih)
      (Nat.ble u (lat kr))) (Nat.ble (lat kl) u)) Zs
def S0 : ℕ := lit% (1106135170572500695891942218396651242823468309379380347383926950216250597869443342636461845530322797379299938479018464551288855599*2^224)/2^430/5
def c64 : ℕ := lit% 64*2^224
/-- weight of a node: `L` the length, `q` half the coefficient of the rule -/
noncomputable def wei (x L q : ℕ) : ℕ :=
  mu (mu (mu S0 (expo (Nat.div (mu (Nat.add (Nat.sub x c64) (Nat.sub c64 x)) (Nat.add (Nat.sub x c64) (Nat.sub c64 x))) (nat_lit 50)))) L) q
inductive Cel | mk (kl kr ML MR : ℕ) (p : Pts)
noncomputable def fl (m b M : ℕ) : ℕ := Nat.shiftRight (Nat.land M m) b
/-- mass and first moment, digits `r` and `r+52` -/
noncomputable def mom1 (be u D A B : ℕ) (k : ℕ → ℕ → Cel) : Cel :=
  seqN (Nat.add A (Nat.mul be D)) fun A => seqN (Nat.add B (Nat.mul (mu be u) D)) fun B => k A B
noncomputable def pk2 (A B : ℕ) : ℕ := Nat.add (fl mP (nat_lit 224) A) (Nat.shiftLeft (fl mP (nat_lit 224) B) (nat_lit 26624))
noncomputable def moms (kl kr L : ℕ) (p0 : Pts) (qs : List ℕ) : Pts → ℕ → ℕ → ℕ → ℕ → Cel :=
  List.rec (motive := fun _ => Pts → ℕ → ℕ → ℕ → ℕ → Cel)
    (fun _ A B C D => seqN (pk2 A B) fun A => seqN (pk2 C D) fun C => Cel.mk kl kr A C p0)
    (fun q _ ih p A B C D => Pts.rec (motive := fun _ => Cel) (Cel.mk kl kr (nat_lit 0) (nat_lit 0) Pts.nil)
      (fun x u DL DR t _ => seqN (wei x L q) fun w =>
        mom1 (mu w (bex DL)) u DL A B fun A B => mom1 (mu w (bex DR)) u DR C D fun C D => ih t A B C D) p) qs
inductive Cels | nil | cons (kl kr ML MR : ℕ) (p : Pts) (t : Cels)
/-- `cs` cuts, `Cs` coefficients, `ks` lattice points `kl, kr` in turn -/
noncomputable def cells (Zs : List (List ℕ)) (qs : List ℕ) (Cs : List (List ℕ)) : List ℕ → List ℕ → Cels :=
  List.rec (motive := fun _ => List ℕ → List ℕ → Cels) (fun _ _ => Cels.nil)
    (fun C _ ih cs ks => Cel.rec (motive := fun _ => Cels) (fun kl kr a c p => Cels.cons kl kr a c p (ih (tl cs) (tl (tl ks))))
      ((fun p => moms (hd ks) (hd (tl ks)) (Nat.sub (hd (tl cs)) (hd cs)) p qs p (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))
        (points C (hd cs) (hd (tl cs)) (hd ks) (hd (tl ks)) Zs))) Cs

/-! ### Receiver -/
inductive Act | nil | cons (M : ℕ) (p : List ℕ) (r : Act)
/-- add the contributions of all active cells at one lattice point; a cell with an exhausted table is dropped -/
noncomputable def step (a : Act) : ℕ → (ℕ → Act → List ℕ) → List ℕ :=
  Act.rec (motive := fun _ => ℕ → (ℕ → Act → List ℕ) → List ℕ) (fun s k => k s Act.nil)
    (fun M p _ ih s k => List.rec (motive := fun _ => List ℕ) (ih s k)
      (fun t p' _ => ih (Nat.add s (Nat.land (Nat.mul t M) mD)) fun s r => k s (Act.cons M p' r)) p) a
noncomputable def pass1 (n : ℕ) : Act → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => Act → List ℕ → List ℕ) (fun _ acc => acc)
    (fun _ ih a acc => step a (nat_lit 0) fun s a => ih a (List.cons s acc)) n
/-- receiver plus 64 at scale `2^96` from the packed sums -/
noncomputable def quo (s : ℕ) : ℕ := Nat.div (Nat.shiftLeft (Nat.shiftRight s (nat_lit 52736)) (nat_lit 96)) (Nat.land (Nat.shiftRight s (nat_lit 26112)) m1)
/-- a number and its square -/
noncomputable def sq2 (L : ℕ) : ℕ := Nat.add L (Nat.shiftLeft (Nat.shiftRight (Nat.mul L L) (nat_lit 96)) (nat_lit 232))
noncomputable def pass2 (l : List ℕ) : Act → List ℕ → List ℕ :=
  List.rec (motive := fun _ => Act → List ℕ → List ℕ) (fun _ acc => acc)
    (fun s _ ih a acc => step a s fun s a => seqN (sq2 (quo s)) fun q => ih a (List.cons q acc)) l
/-- cells to the left of a segment starting at `lo` -/
noncomputable def actR (T : List ℕ) (lo : ℕ) (c : Cels) : Act :=
  Cels.rec (motive := fun _ => Act) Act.nil (fun kl _ ML _ _ _ ih => Act.cons ML (dropL T (Nat.sub lo kl)) ih) c
/-- cells to the right of a segment with last point `hi` -/
noncomputable def actL (T : List ℕ) (hi : ℕ) (c : Cels) : Act :=
  Cels.rec (motive := fun _ => Act) Act.nil (fun _ kr _ MR _ _ ih => Act.cons MR (dropL T (Nat.sub kr hi)) ih) c
/-- receivers on `lo ≤ k < lo+n` in decreasing order -/
noncomputable def seg (T : List ℕ) (lo n : ℕ) (cl cr : Cels) : List ℕ :=
  pass2 (pass1 n (actL T (Nat.pred (Nat.add lo n)) cr) List.nil) (actR T lo cl) List.nil

/-! ### Rows -/
/-- the table for the rows: `n` entries -/
noncomputable def tabS (T : List ℕ) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => List.nil)
    (fun t _ ih n => Nat.rec (motive := fun _ => List ℕ) List.nil (fun m _ => seqN (fl mT (nat_lit 116) t) fun t => List.cons t (ih m)) n) T
/-- `∑ t q` over two lists, then `z` on what remains of the first -/
noncomputable def zA (z : List ℕ → ℕ) (T : List ℕ) : List ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => nat_lit 0) (fun t T ih H =>
    List.rec (motive := fun _ => ℕ) (z (List.cons t T)) (fun q H _ => Nat.add (ih H) (Nat.mul t q)) H) T
noncomputable def zB (z : List ℕ → ℕ → ℕ) (T : List ℕ) : List ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ) (fun _ _ => nat_lit 0) (fun t T ih H j =>
    List.rec (motive := fun _ => ℕ) (z (List.cons t T) j) (fun q H _ => Nat.add (ih H (Nat.succ j)) (Nat.mul (Nat.mul t q) j)) H) T
noncomputable def zC (T : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => nat_lit 0) (fun t _ ih j => Nat.add (ih (Nat.succ j)) (Nat.mul t j)) T
inductive S6 | mk (a0 a1 a2 b0 b1 b2 : ℕ)
noncomputable def sums (H1 H2 T : List ℕ) (j a0 b0 : ℕ) : S6 :=
  seqN (zA (fun T => zA (fun _ => nat_lit 0) T H2) T H1) fun A =>
  seqN (zB (fun T j => zB (fun _ _ => nat_lit 0) T H2 j) T H1 j) fun B =>
  seqN (fl mA (nat_lit 96) A) fun a1 => seqN (fl mB (nat_lit 328) A) fun a2 =>
  seqN (fl mA (nat_lit 96) B) fun b1 => seqN (fl mB (nat_lit 328) B) fun b2 => S6.mk a0 a1 a2 b0 b1 b2
/-- one side of a row before the factor `exp (-d²/2)`: `far` the part of the sign of `y-u`, all times 2 -/
noncomputable def half (r : Bool) (U d b UU a0 a1 a2 b0 b1 b2 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  (fun sq sj => Bool.rec (motive := fun _ => Bool)
    (k (mu b (Nat.add (Nat.mul (mu U a0) (nat_lit 2)) (mu d sq))) (mu b (Nat.add (Nat.mul a1 (nat_lit 2)) sj)) (mu b sq))
    (k (mu b (Nat.add (Nat.mul (mu U a0) (nat_lit 2)) sj)) (mu b (Nat.add (Nat.mul a1 (nat_lit 2)) (mu d sq))) (mu b sq)) r)
  (Nat.sub (Nat.add (mu UU a0) a2) (Nat.mul (mu U a1) (nat_lit 2)))
  (Nat.div (Nat.sub (Nat.add (mu UU b0) b2) (Nat.mul (mu U b1) (nat_lit 2))) (nat_lit 135))
noncomputable def ds (A D : ℕ) : ℕ := Nat.shiftRight (dot A D) (nat_lit 108)
noncomputable def side (r : Bool) (S : S6) (U d D : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  S6.rec (motive := fun _ => Bool) (fun a0 a1 a2 b0 b1 b2 =>
    half r U d (bex D) (mu U U) (ds a0 D) (ds a1 D) (ds a2 D) (ds b0 D) (ds b1 D) (ds b2 D) k) S
noncomputable def gd (b x : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false x b
/-- the row plus 1 -/
noncomputable def gval (U x p n p' n' : ℕ) : ℕ :=
  Nat.sub (Nat.add one (Nat.add (Nat.div (Nat.add p p') (nat_lit 270)) (Nat.div U (nat_lit 25))))
    (Nat.add (Nat.div (Nat.add n n') (nat_lit 270)) (Nat.div x (nat_lit 25)))
noncomputable def cval (U x c c' : ℕ) : ℕ :=
  Nat.add (Nat.div (Nat.add c c') (nat_lit 135)) (Nat.div (mu (Nat.add (Nat.sub x U) (Nat.sub U x)) (Nat.add (Nat.sub x U) (Nat.sub U x))) (nat_lit 25))
/-- all points of a cell against the results, scale `2^96` -/
noncomputable def gRows (kl kr : ℕ) (SR SL : S6) (gs : List ℕ) : Pts → Bool :=
  List.rec (motive := fun _ => Pts → Bool) (fun _ => true) (fun g _ ih p => Pts.rec (motive := fun _ => Bool) false (fun x u DL DR t _ =>
    gd (side true SR u (Nat.sub u (lat kl)) DL fun p n _ => side false SL u (Nat.sub (lat kr) u) DR fun p' n' _ =>
      Nat.beq (Nat.shiftRight (gval u x p n p' n') (nat_lit 128)) g) (ih t)) p) gs
noncomputable def cRows (kl kr : ℕ) (SR SL : S6) (gs : List ℕ) : Pts → Bool :=
  List.rec (motive := fun _ => Pts → Bool) (fun _ => true) (fun g _ ih p => Pts.rec (motive := fun _ => Bool) false (fun x u DL DR t _ =>
    gd (side true SR u (Nat.sub u (lat kl)) DL fun _ _ c => side false SL u (Nat.sub (lat kr) u) DR fun _ _ c' =>
      Nat.beq (Nat.shiftRight (cval u x c c') (nat_lit 128)) g) (ih t)) p) gs
noncomputable def dropP (n : ℕ) : Pts → Pts :=
  Nat.rec (motive := fun _ => Pts → Pts) (fun p => p) (fun _ ih p => Pts.rec (motive := fun _ => Pts) Pts.nil (fun _ _ _ _ t _ => ih t) p) n
/-- `a0`, `b0`: sums over the whole table for the rows -/
noncomputable def cellOk (T : List ℕ) (a0 b0 : ℕ) (Sa Sb Sc Sd : List ℕ) (kl kr : ℕ) (p : Pts) (gs es : List ℕ) : Bool :=
  (fun j T' => S6.rec (motive := fun _ => Bool) (fun a0 a1 a2 b0 b1 b2 => S6.rec (motive := fun _ => Bool) (fun c0 c1 c2 d0 d1 d2 =>
      gd (gRows kl kr (S6.mk a0 a1 a2 b0 b1 b2) (S6.mk c0 c1 c2 d0 d1 d2) gs p)
        (cRows kl kr (S6.mk a0 a1 a2 b0 b1 b2) (S6.mk c0 c1 c2 d0 d1 d2) es (dropP (nat_lit 48) p)))
    (seqN (sumL T') fun a0 => seqN (zC T' j) fun b0 => sums Sb Sa T' j a0 b0)) (sums (revL Sc List.nil) (revL Sd List.nil) T (nat_lit 0) a0 b0))
  (Nat.succ (Nat.sub kr kl)) (dropL T (Nat.succ (Nat.sub kr kl)))
noncomputable def hdL (l : List (List ℕ)) : List ℕ := List.rec (motive := fun _ => List ℕ) List.nil (fun a _ _ => a) l
noncomputable def tlL (l : List (List ℕ)) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) List.nil (fun _ t _ => t) l
/-- the fourteen segments -/
noncomputable def segs (T : List ℕ) (c : Cels) : Cels → ℕ → List (List ℕ) :=
  Cels.rec (motive := fun _ => Cels → ℕ → List (List ℕ)) (fun cl lo => List.cons (seg T lo (nat_lit 1600) cl Cels.nil) List.nil)
    (fun kl kr a c p t ih cl lo => List.cons (seg T lo (Nat.sub kl lo) cl (Cels.cons kl kr a c p t))
      (ih (Cels.cons kl kr a c p cl) kl)) c
noncomputable def allOk (T : List ℕ) (a0 b0 : ℕ) (c : Cels) : List ℕ → List (List ℕ) → List (List ℕ) → List (List ℕ) → Bool :=
  Cels.rec (motive := fun _ => List ℕ → List (List ℕ) → List (List ℕ) → List (List ℕ) → Bool) (fun _ _ _ _ => true)
    (fun kl kr _ _ p _ ih Sa S gs es => gd (cellOk T a0 b0 Sa (hdL S) (hdL (tlL S)) (hdL (tlL (tlL S))) kl kr p (hdL gs) (hdL es))
      (ih (hdL S) (tlL S) (tlL gs) (tlL es))) c
noncomputable def check (T : List ℕ) (Zs : List (List ℕ)) (qs : List ℕ) (Cs : List (List ℕ)) (cs ks : List ℕ) (gs es : List (List ℕ)) : Bool :=
  (fun c T' => seqN (sumL T') fun a0 => seqN (zC T' (nat_lit 0)) fun b0 =>
    allOk T' a0 b0 c List.nil (segs T c Cels.nil (Nat.sub (hd ks) (nat_lit 1600))) gs es) (cells Zs qs Cs cs ks) (tabS T (nat_lit 1600))
end Bp
