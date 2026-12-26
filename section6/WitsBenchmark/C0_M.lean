/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PG_M

@[expose] public section

/-! ### C0 -/
section
/-! Lane B: the additional test of a panel (structure `Tame`, digits of the moments, exponents of the blocks). Definitions only. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Pan
def cC (cd : List Cd) (n : Nat) : Nat := (cd.map Cd.c).getD n 0
def cE (cd : List Cd) (n : Nat) : Nat := (cd.map Cd.sh).getD n 0
def nearE (a b w : Nat) : Bool := Nat.ble a (b+w) && Nat.ble b (a+w)
def tameT (m : Nat) (cd : List Cd) : Bool :=
  Nat.ble 2 m && Nat.ble m 12 && Nat.ble 2000 (cC cd 0) &&
  ((List.range m).all fun j => Nat.ble (cC cd j+880) (cC cd (j+1)) && Nat.ble (cC cd (j+1)) (cC cd j+1200) && nearE (cE cd j) (cE cd (j+1)) 20 &&
    (Nat.beq j 0 || Nat.beq (j+1) m || nearE (cE cd j) (cE cd (j+1)) 12)) &&
  Nat.ble (cC cd 0+1100) (cC cd 1) && Nat.ble (cC cd (m-1)+1100) (cC cd m) && Nat.ble (cC cd 0+2110) (cC cd 2) && Nat.ble (cC cd (m-2)+2110) (cC cd m) &&
  Nat.ble (cE cd 1) (cE cd 0) && Nat.ble (cE cd (m-1)) (cE cd m) && ((List.range (m+1)).all fun i => Nat.ble (cE cd i) 48)
def smallT (m : Nat) (As : List (List Nat)) : Bool :=
  (List.range (m+1)).all fun i => (List.range 21).all fun n => (List.range 24).all fun k =>
    Nat.ble (2^124) ((As.getD i []).getD n 0/2^(256*k)%2^256+2^92) && Nat.ble ((As.getD i []).getD n 0/2^(256*k)%2^256) (2^124+2^92)
def reachT (m : Nat) (cd : List Cd) (j : Nat) (s : Sg) : Bool :=
  (List.range (m+1)).all fun l => Nat.blt (l+2) j || Nat.blt (j+1) l || (Nat.ble s.b.hm (cE cd l+40) && Nat.ble s.b'.hm (cE cd l+40))
/-- the additional test of a panel with the segments `sg 0 .. sg (m+1)` -/
def extraT (m : Nat) (p : Pd) (As : List (List Nat)) (sg : List Sg) : Bool :=
  tameT m p.cd && smallT m As && (List.range (m+2)).all fun j => reachT m p.cd j (sg.getD j ⟨0,⟨0,0,1000,0⟩,⟨0,0,1000,0⟩,.bad,0,0,0,0⟩)
end Pan
end

/-! ### PSide -/
section
/-! The packed sums `T, N` on the mesh, computed column by column: a column is the digit `k` (coefficient of `v^k`) at all mesh points, 256 bits per
point, without gaps. A product with the Gaussian table is then (dense table column) times (one digit of a moment) instead of (table column with one
used slot in 24) times (whole moment): 24 to 48 times fewer limb products. The 24 columns are put together to one number with 6144 bits per point
by `trans`, and `walk` gets it as before (with 0 as the two descending numbers: the left sides use the table in reversed order). -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Pan
/-! ### Table columns: digit `n` of row `l` in slot `l` (`Hs`), in slot `1600-l` (`Hr`) -/
noncomputable def dg (a s : ℕ) : ℕ := Nat.land (Nat.shiftRight a s) X1
noncomputable def colF (s : ℕ) (rows : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun r _ ih => Nat.add (dg r s) (Nat.shiftLeft ih 256)) rows
noncomputable def colsF (rows : List ℕ) (n : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ ih s => colF s rows::ih (Nat.add s 256)) n
/-- the literals `Hs, Hr` are the columns of the table -/
noncomputable def tabT (g : Gd) (Hs Hr : List ℕ) : Bool :=
  rowsG false g fun rows => gd (eqL (colsF rows 20 0) Hs) false (eqL (colsF (revL rows []) 20 0) Hr)

/-! ### Sums of one cell for the digit at bit `s` -/
/-- the four numbers of a digit: `T, N` with their bias parts; the cell contributes `(tp-tn, np-nn)` -/
structure K4 where
  tp : ℕ
  tn : ℕ
  np : ℕ
  nn : ℕ
/-- sums over the even and the odd orders of table column times digit of the moment, and of the next moment -/
noncomputable def prodD (s : ℕ) (H : List ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → K4) → K4 :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → K4) → K4) (fun _ a b c d k => k a b c d)
    (fun h _ ih A a b c d k => List.rec (motive := fun _ => K4) ⟨0,0,0,0⟩ (fun a0 A _ => List.rec (motive := fun _ => K4) ⟨0,0,0,0⟩ (fun a1 _ _ =>
      ih A b (Nat.add a (Nat.mul h (dg a0 s))) d (Nat.add c (Nat.mul h (dg a1 s))) k) A) A) H
/-- right side: all orders with sign `+`; `w` = bias part of `T` -/
noncomputable def right (c4 w : ℕ) (H A : List ℕ) (s : ℕ) : K4 :=
  prodD s H A 0 0 0 0 fun te tt xe xo => ⟨Nat.add te tt,w,Nat.add (Nat.mul (Nat.add te tt) c4) (Nat.mul (Nat.add xe xo) 135),Nat.mul w (Nat.add c4 135)⟩
/-- left side, reversed table: odd orders with sign `-`, and without the centre (slot 1600), which belongs to the right side;
`we, wo` = bias parts of the even and the odd orders -/
noncomputable def left (c4 we wo : ℕ) (H A : List ℕ) (s : ℕ) : K4 :=
  prodD s H A 0 0 0 0 fun te tt xe xo =>
    List.rec (motive := fun _ => K4) ⟨0,0,0,0⟩ (fun a0 A' _ => List.rec (motive := fun _ => K4) ⟨0,0,0,0⟩ (fun a1 _ _ =>
      (fun lp lm => ⟨lp,lm,Nat.add (Nat.mul lp c4) (Nat.mul (Nat.add xe (Nat.add wo (Nat.shiftLeft 1 409828))) 135),
        Nat.add (Nat.mul lm c4) (Nat.mul (Nat.add xo (Nat.add we (Nat.shiftLeft (dg a1 s) 409704))) 135)⟩)
      (Nat.add te (Nat.add wo (Nat.shiftLeft 1 409828))) (Nat.add tt (Nat.add we (Nat.shiftLeft (dg a0 s) 409704)))) A') A
noncomputable def each (f : ℕ → K4) : List K4 := Nat.rec (motive := fun _ => ℕ → List K4) (fun _ => []) (fun _ ih s => f s::ih (Nat.add s 256)) 24 0
noncomputable def altN (l : List ℕ) : ℕ → ℕ → (ℕ → ℕ → List K4) → List K4 :=
  List.rec (motive := fun _ => ℕ → ℕ → (ℕ → ℕ → List K4) → List K4) (fun a b k => k a b) (fun h _ ih a b k => ih b (Nat.add a h) k) l
/-- the digits of cell `n-2` of the panel (`[]` when there is no such cell) -/
noncomputable def cellD (rt : Bool) (H : List ℕ) (cd : List Cd) (As : List (List ℕ)) (n : ℕ) (k : ℕ → ℕ → List K4 → St) : St :=
  Nat.rec (motive := fun _ => St) (k 0 0 []) (fun n _ => Nat.rec (motive := fun _ => St) (k 0 0 []) (fun n _ =>
    List.rec (motive := fun _ => St) (k 0 0 []) (fun d _ _ => Cd.rec (motive := fun _ => St) (fun c sh _ =>
      k c sh (altN H 0 0 fun e o => (fun we wo => gd rt (each (left (Nat.mul 4 c) we wo H (nthD [] As n)))
        (each (right (Nat.mul 4 c) (Nat.add we wo) H (nthD [] As n)))) (Nat.shiftLeft e 124) (Nat.shiftLeft o 124))) d) (dropL n cd)) n) n

/-! ### Columns of a block -/
/-- slots `k0-c ..` of a column of a right side, `z = 2^(256 slots)-1`, times `2^(hm-sh)` -/
noncomputable def cR (z k0 hm c sh a : ℕ) : ℕ := Nat.shiftLeft (Nat.land (Nat.shiftRight a (Nat.mul 256 (Nat.sub k0 c))) z) (Nat.sub hm sh)
/-- slots of a left side: `k` is in slot `1600-(c-k)` -/
noncomputable def cL (z k0 hm c sh a : ℕ) : ℕ :=
  gd (Nat.ble (Nat.sub c k0) 1600) (Nat.shiftLeft (Nat.land (Nat.shiftLeft a (Nat.mul 256 (Nat.sub (Nat.sub c k0) 1600))) z) (Nat.sub hm sh))
    (Nat.shiftLeft (Nat.land (Nat.shiftRight a (Nat.mul 256 (Nat.sub 1600 (Nat.sub c k0)))) z) (Nat.sub hm sh))
/-- add the columns `cut (p x) - cut (q x)` of a cell to `U` -/
noncomputable def addK (cut : ℕ → ℕ) (p q : K4 → ℕ) (l : List K4) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun U => U) (fun x _ ih U => List.rec (motive := fun _ => List ℕ) []
    (fun u U _ => Nat.sub (Nat.add u (cut (p x))) (cut (q x))::ih U) U) l

/-! ### From columns to rows -/
/-- numbers `2^g-1` in `2^n` places of stride `s` -/
noncomputable def ones (n s g : ℕ) : ℕ := rept n s (Nat.pred (Nat.shiftLeft 1 g))
/-- stretch: `2^d` places of `w` bits from stride `w` to stride `(e+1) w` -/
noncomputable def stretch (e w d : ℕ) (x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x) (fun j ih x =>
    (fun y => ih (Nat.add y (Nat.shiftLeft (Nat.sub x y) (Nat.mul e (Nat.shiftLeft w j)))))
      (Nat.land x (ones (Nat.sub d (Nat.succ j)) (Nat.mul (Nat.succ e) (Nat.shiftLeft w (Nat.succ j))) (Nat.shiftLeft w j)))) d x
/-- neighbours in one number of double width -/
noncomputable def pairs (w d : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → Bool → List ℕ) (fun _ _ => []) (fun x _ ih p b => gd b (ih (stretch 1 w d x) true)
    (Nat.add p (Nat.shiftLeft (stretch 1 w d x) w)::ih 0 false)) l 0 false
/-- three neighbours in one number -/
noncomputable def triple (w d : ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add (stretch 2 w d x) (Nat.shiftLeft ih w)) l
/-- 24 columns with `2^d` places of 256 bits to `2^d` places of 24 digits -/
noncomputable def trans (d : ℕ) (l : List ℕ) : ℕ := triple 2048 d (pairs 1024 d (pairs 512 d (pairs 256 d l)))

/-! ### Receiver -/
noncomputable def tpK (x : K4) : ℕ := K4.rec (motive := fun _ => ℕ) (fun a _ _ _ => a) x
noncomputable def tnK (x : K4) : ℕ := K4.rec (motive := fun _ => ℕ) (fun _ a _ _ => a) x
noncomputable def npK (x : K4) : ℕ := K4.rec (motive := fun _ => ℕ) (fun _ _ a _ => a) x
noncomputable def nnK (x : K4) : ℕ := K4.rec (motive := fun _ => ℕ) (fun _ _ _ a => a) x
noncomputable def same (n x : ℕ) : List ℕ := Nat.rec (motive := fun _ => List ℕ) [] (fun _ ih => x::ih) n
/-- `block` from the digits of the cells `p, q` on the left and `r, s` on the right; `2^d` places, `n ≤ 2^d` of them are used -/
noncomputable def blockD (d : ℕ) (b : Bk) (pc ps : ℕ) (p : List K4) (qc qs : ℕ) (q : List K4) (rc rs : ℕ) (r : List K4) (sc ss : ℕ) (s : List K4) (st : St) : St :=
  Bk.rec (motive := fun _ => St) (fun k0 n hm t0 =>
    (fun z U => (fun col => walk hm t0 d n (Nat.shiftLeft 6144 d) (trans d (col tpK tnK)) (trans d (col npK nnK)) 0 0 st)
      (fun f g => addK (cR z k0 hm pc ps) f g p (addK (cR z k0 hm qc qs) f g q (addK (cL z k0 hm rc rs) f g r (addK (cL z k0 hm sc ss) f g s U)))))
    (Nat.pred (Nat.shiftLeft 1 (Nat.shiftLeft 256 d))) (same 24 (rept d 256 (Nat.shiftLeft 1 255)))) b
/-- `segV` with the sums by columns; `d` = 10 for the inner segments, 11 for the first and the last one -/
noncomputable def segW (g : Gd) (Hs Hr : List ℕ) (d : ℕ) (cd : List Cd) (As : List (List ℕ)) (s : Sg) : List ℕ :=
  Sg.rec (motive := fun _ => List ℕ) (fun j b b' st rn rf ln lf => rowsG [] g fun rows =>
    St.rec (motive := fun _ => List ℕ) [] (fun _ _ _ out => segL (rowsEO rows) rn rf ln lf out)
      (cellD true Hs cd As j fun pc ps p => cellD true Hs cd As (Nat.succ j) fun qc qs q =>
        cellD false Hr cd As (Nat.succ (Nat.succ j)) fun rc rs r => cellD false Hr cd As (Nat.succ (Nat.succ (Nat.succ j))) fun sc ss s =>
        stF (blockD d b pc ps p qc qs q rc rs r sc ss s st) fun st => blockD d b' pc ps p qc qs q rc rs r sc ss s st)) s
/-- the results of segment `s` are `S` -/
noncomputable def segU (g : Gd) (Hs Hr : List ℕ) (d : ℕ) (p : Pd) (As : List (List ℕ)) (s : Sg) (S : List ℕ) : Bool :=
  Pd.rec (motive := fun _ => Bool) (fun _ _ _ _ _ cd _ _ _ _ _ _ _ _ _ => eqL (segW g Hs Hr d cd As s) S) p
noncomputable def tabN (g : Gd) (rev : Bool) : ℕ := rowsG 0 g fun rows => pk 409856 (colsF (gd rev rows (revL rows [])) 20 0)
end Pan
end

/-! ### PanGate -/
section
/-! A separate test for a panel, `gate`: facts that `cellsT` and `rowsT'` use without testing them. It recomputes the values of the trial (cheap)
and reads the literal moments `As`; so it is one more small theorem per panel, and the theorems of the stages need not be run again.
1. The lists `combs Ts _` are complete (a failed reduction in `combs` or `ders` cuts the list off, silently).
2. The derivatives of the Chebyshev polynomials up to order 20 are there.
3. Every cell has 21 moments, its offsets are at most 0.27 (first and last cell) or 0.20 on `[-1.15,1.15]`, its mass lies between
   `3 2^84` and `2^91` (in units `2^-104`), and the moment 20 is at most 1/24 or `2^-12` of the mass. Definitions only. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Pan
/-- as many numbers as lists -/
noncomputable def sameLen (V : List ℕ) : List (List ℤ) → Bool :=
  List.rec (motive := fun _ => List (List ℤ) → Bool) (fun cs => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) cs)
    (fun _ _ ih cs => List.rec (motive := fun _ => Bool) false (fun _ cs _ => ih cs) cs) V
/-- sum of the absolute values of the digits -/
noncomputable def nrm (U : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ a => a)
    (fun _ ih U a => fc (Nat.land U X1) fun d =>
      fc (Nat.add a (Nat.add (Nat.sub d (nat_lit 21267647932558653966460912964485513216)) (Nat.sub (nat_lit 21267647932558653966460912964485513216) d))) fun a =>
      fc (Nat.shiftRight U 256) fun U => ih U a) 24 U 0
/-- `1024 T_k(1.15)`, rounded up -/
def TW15 : List ℕ := [1024, 1179, 1686, 2698, 4519, 7696, 13181, 22620, 38844, 66721, 114615]
/-- weighted sum of the norms of the values of the trial: `1024 |s|` for all nodes in `[-1.15,1.15]` -/
noncomputable def offN (V : List ℕ) : List ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ) (fun _ a => a) (fun v _ ih ws a => List.rec (motive := fun _ => ℕ) (nat_lit 1606938044258990275541962092341162602522202993782792835301376)
    (fun w ws _ => fc (Nat.add a (Nat.mul (nrm v) w)) fun a => ih ws a) ws) V
/-- twice the constant digit minus the norm: at most the smallest value -/
noncomputable def low (a : ℕ) : ℕ := Nat.sub (Nat.shiftLeft (Nat.sub (Nat.land a X1) (nat_lit 21267647932558653966460912964485513216)) 1) (nrm a)
/-- size tests of one cell; `b`: first or last cell -/
noncomputable def sizeC (b : Bool) (A V : List ℕ) : Bool :=
  gd (Nat.beq (List.rec (motive := fun _ => ℕ) 0 (fun _ _ n => Nat.succ n) A) (nat_lit 21)) false
  (gd (Nat.ble (offN V TW15 0) (gd b (nat_lit 4153837486827862102824397063376076) (nat_lit 5607680607217613838812936035557703))) false
  (gd (Nat.ble (nrm (nthL A 0)) (nat_lit 2475880078570760549798248448)) false
  (fc (low (nthL A 0)) fun m => gd (Nat.ble (nat_lit 58028439341502200385896448) m) false
    (fc (nrm (nthL A 20)) fun a => Nat.ble (gd b (Nat.shiftLeft a 12) (Nat.mul a (nat_lit 24))) m))))
/-- all cells; `b` is true in front of the first one -/
noncomputable def gateC (Ts : List ℕ) (shift : ℕ) (cells : List (List (List ℤ))) : List Cd → List (List ℕ) → Bool → Bool :=
  List.rec (motive := fun _ => List Cd → List (List ℕ) → Bool → Bool)
    (fun ds As _ => List.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) As) (fun _ _ _ => false) ds)
    (fun cs rest ih ds As b => List.rec (motive := fun _ => Bool) false (fun d ds _ => List.rec (motive := fun _ => Bool) false (fun A As _ =>
      List.rec (motive := fun _ => Bool) false (fun c0 cs _ => Cd.rec (motive := fun _ => Bool) (fun c _ _ =>
        comb false Ts P0c (Nat.add (Nat.shiftLeft shift 104) (Nat.div (Nat.shiftLeft c 208) 135)) c0 fun v0 => fL false (combs Ts cs) fun V =>
        gd (sameLen V cs) false (gd (sizeC (gd b (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) rest) true) A (v0::V)) false (ih ds As false))) d) cs) As) ds) cells
noncomputable def gate (p : Pd) (As : List (List ℕ)) : Bool :=
  Pd.rec (motive := fun _ => Bool) (fun x x1 pin cuts cells cd _ _ _ _ _ _ _ _ _ => chebs false x fun Ts => mc false pin x1 fun shift =>
    fL false (combs Ts cuts) fun ps => gd (sameLen ps cuts) false
      (gd (Nat.ble 1 (nthL (ders x (List.rec (motive := fun _ => List ℕ) [] (fun _ t _ => t) Ts) one N0 []) 18)) false (gateC Ts shift cells cd As true))) p
end Pan
end
