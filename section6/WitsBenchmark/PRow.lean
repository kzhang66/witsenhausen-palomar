/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M

@[expose] public section

/-! Row sums digit by digit: `∑_l h_n(l) b_l` is computed for each digit `k` of the receiver values as (whole table row) times (one digit), so the
number `k` of a list has the orders `n < 20` in its slots of 256 bits. The row stage reads the moment `n` as the column `n` of that list. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Pan
/-- the rows `1 ≤ l ≤ 1361`, orders below 20 -/
noncomputable def rowsM (rows : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun _ t _ => Nat.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun _ ih l => List.rec (motive := fun _ => List ℕ) [] (fun r l _ => Nat.land r (Nat.pred (Nat.shiftLeft 1 5120))::ih l) l) LR t) rows
noncomputable def dotN (s : ℕ) (f : ℕ × ℕ → ℕ) (rs : List ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ) (fun _ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 k => a0::a1::a2::a3::a4::a5::a6::a7::a8::a9::a10::a11::a12::a13::a14::a15::a16::a17::a18::a19::a20::a21::a22::a23::k) (fun r _ ih ps a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 k =>
    List.rec (motive := fun _ => List ℕ) (a0::a1::a2::a3::a4::a5::a6::a7::a8::a9::a10::a11::a12::a13::a14::a15::a16::a17::a18::a19::a20::a21::a22::a23::k) (fun p ps _ => (fun x => ih ps (Nat.add a0 (Nat.mul r (dg x (Nat.add s 0)))) (Nat.add a1 (Nat.mul r (dg x (Nat.add s 256)))) (Nat.add a2 (Nat.mul r (dg x (Nat.add s 512)))) (Nat.add a3 (Nat.mul r (dg x (Nat.add s 768)))) (Nat.add a4 (Nat.mul r (dg x (Nat.add s 1024)))) (Nat.add a5 (Nat.mul r (dg x (Nat.add s 1280)))) (Nat.add a6 (Nat.mul r (dg x (Nat.add s 1536)))) (Nat.add a7 (Nat.mul r (dg x (Nat.add s 1792)))) (Nat.add a8 (Nat.mul r (dg x (Nat.add s 2048)))) (Nat.add a9 (Nat.mul r (dg x (Nat.add s 2304)))) (Nat.add a10 (Nat.mul r (dg x (Nat.add s 2560)))) (Nat.add a11 (Nat.mul r (dg x (Nat.add s 2816)))) (Nat.add a12 (Nat.mul r (dg x (Nat.add s 3072)))) (Nat.add a13 (Nat.mul r (dg x (Nat.add s 3328)))) (Nat.add a14 (Nat.mul r (dg x (Nat.add s 3584)))) (Nat.add a15 (Nat.mul r (dg x (Nat.add s 3840)))) (Nat.add a16 (Nat.mul r (dg x (Nat.add s 4096)))) (Nat.add a17 (Nat.mul r (dg x (Nat.add s 4352)))) (Nat.add a18 (Nat.mul r (dg x (Nat.add s 4608)))) (Nat.add a19 (Nat.mul r (dg x (Nat.add s 4864)))) (Nat.add a20 (Nat.mul r (dg x (Nat.add s 5120)))) (Nat.add a21 (Nat.mul r (dg x (Nat.add s 5376)))) (Nat.add a22 (Nat.mul r (dg x (Nat.add s 5632)))) (Nat.add a23 (Nat.mul r (dg x (Nat.add s 5888)))) k) (f p)) ps) rs
noncomputable def p1 (p : ℕ × ℕ) : ℕ := Prod.rec (motive := fun _ => ℕ) (fun a _ => a) p
noncomputable def p2 (p : ℕ × ℕ) : ℕ := Prod.rec (motive := fun _ => ℕ) (fun _ a => a) p
noncomputable def dots (f : ℕ × ℕ → ℕ) (rs : List ℕ) (ps : List (ℕ × ℕ)) : List ℕ := dotN 0 f rs ps 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 []
/-- results of a segment, nine lists: `[b0, d0]` at the left centre; then sums with the receiver and with its square for the right sum of cell
`j-1`, the right sum of cell `j-2`, the left sum of cell `j`, the left sum of cell `j+1` -/
noncomputable def segR (rs : List ℕ) (rn rf ln lf : ℕ) (out : List (ℕ × ℕ)) : List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ)) [] (fun p asc _ => [[p1 p,p2 p],dots p1 (dropL rn rs) asc,dots p2 (dropL rn rs) asc,
    dots p1 (dropL rf rs) (p::asc),dots p2 (dropL rf rs) (p::asc),dots p1 (dropL ln rs) out,dots p2 (dropL ln rs) out,
    dots p1 (dropL lf rs) out,dots p2 (dropL lf rs) out]) (revL out [])
noncomputable def eqLL (l : List (List ℕ)) : List (List ℕ) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → Bool) (fun m => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) m)
    (fun a _ ih m => List.rec (motive := fun _ => Bool) false (fun b m _ => gd (eqL a b) false (ih m)) m) l
noncomputable def segY (g : Gd) (Hs Hr : List ℕ) (d : ℕ) (cd : List Cd) (As : List (List ℕ)) (s : Sg) : List (List ℕ) :=
  Sg.rec (motive := fun _ => List (List ℕ)) (fun j b b' st rn rf ln lf => rowsG [] g fun rows =>
    St.rec (motive := fun _ => List (List ℕ)) [] (fun _ _ _ out => segR (rowsM rows) rn rf ln lf out)
      (cellD true Hs cd As j fun pc ps p => cellD true Hs cd As (Nat.succ j) fun qc qs q =>
        cellD false Hr cd As (Nat.succ (Nat.succ j)) fun rc rs r => cellD false Hr cd As (Nat.succ (Nat.succ (Nat.succ j))) fun sc ss s =>
        stF (blockD d b pc ps p qc qs q rc rs r sc ss s st) fun st => blockD d b' pc ps p qc qs q rc rs r sc ss s st)) s
/-- the results of segment `s` are `S` -/
noncomputable def segD (g : Gd) (Hs Hr : List ℕ) (d : ℕ) (p : Pd) (As : List (List ℕ)) (s : Sg) (S : List (List ℕ)) : Bool :=
  Pd.rec (motive := fun _ => Bool) (fun _ _ _ _ _ cd _ _ _ _ _ _ _ _ _ => eqLL (segY g Hs Hr d cd As s) S) p

/-! ### Row stage -/
/-- sum of two lists, a missing entry is 0 -/
noncomputable def addZ (l : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun m => m) (fun a t ih m => List.rec (motive := fun _ => List ℕ) (a::t) (fun b m _ => Nat.add a b::ih m) m) l
/-- the twenty moments, highest first: even orders right + left, without the bias `ke` (6144 bits per even order); odd orders right - left;
`e` = the centre, only in order 0 -/
noncomputable def momsD (e ke : ℕ) (R L : List ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List ℕ → List ℕ) (fun _ _ _ acc => acc) (fun _ ih s e ke acc =>
    red T20 M20 120 [] (Nat.sub (Nat.add (Nat.add (Nat.add (colF s R) (colF s L)) e) B20) (Nat.land ke Y1)) fun x =>
    red T20 M20 120 [] (Nat.sub (Nat.add (colF (Nat.add s 256) R) B20) (colF (Nat.add s 256) L)) fun y =>
      ih (Nat.add s 512) 0 (Nat.shiftRight ke 6144) (y::x::acc)) 10 0 e ke []
/-- `rowC` with the moments from the lists of digits -/
noncomputable def rowD (r : Rs) (nds : List Nd) (shift c eN eS : ℕ) (st : Bool) (V : List ℕ) (p0 p1 : ℕ) (S S' T T' : List (List ℕ)) (k : ℕ → ℕ → Bool) : Bool :=
  Rs.rec (motive := fun _ => Bool) (fun _ e0 ke _ zs pc kc sp le ri =>
    fL false (momsD (Nat.mul e0 (nthL (nthD [] S 0) 0)) ke (addZ (nthD [] S 1) (nthD [] S' 3)) (addZ (nthD [] T 5) (nthD [] T' 7))) fun ms =>
    fL false (momsD (Nat.mul e0 (nthL (nthD [] S 0) 1)) ke (addZ (nthD [] S 2) (nthD [] S' 4)) (addZ (nthD [] T 6) (nthD [] T' 8))) fun ds =>
    fc (Nat.mul 4 c) fun x => cent x ms ds zs [] [] fun B D =>
    List.rec (motive := fun _ => Bool) false (fun d0 D' _ =>
    polys kc pc B N0 N0 (revL (revL D' []) [N0]) d0 N0 [] [] fun P Q => fL false P fun P => fL false Q fun Q =>
    gd (allS P V p0 p1 shift c eN nds true) false
    (gd (gd st true (allS P V p0 p1 shift c eS sp true)) false
    (site false V p0 p1 le fun s X => priceT Q shift c s X fun u => site false V p0 p1 ri fun s X => priceT Q shift c s X fun v => k u v))) D) r
noncomputable def rowsAllD (r : Rs) (nds : List Nd) (Ts : List ℕ) (shift : ℕ) (free : ℕ → Bool) (cr : List Cr) :
    List (List (List ℤ)) → List ℕ → List (List (List ℕ)) → ℕ → Bool :=
  List.rec (motive := fun _ => List (List (List ℤ)) → List ℕ → List (List (List ℕ)) → ℕ → Bool) (fun _ _ _ _ => true)
    (fun h _ ih cs ps Ss u => List.rec (motive := fun _ => Bool) false (fun ce cs _ => List.rec (motive := fun _ => Bool) false (fun p0 ps _ =>
      List.rec (motive := fun _ => Bool) false (fun T' Ss _ => Cr.rec (motive := fun _ => Bool) (fun c _ eN eS st eJ =>
        vals Ts shift c ce fun V => rowD r nds shift c eN eS st V p0 (nthL ps 0) (nthD [] Ss 1) (nthD [] Ss 2) (nthD [] Ss 0) T' fun u' v =>
          fc (Nat.sub (Nat.add u N0) u') fun J =>
          gd (gd (Nat.beq u 0) (gd (Nat.beq eJ 0) (norm1 eJ J) (free J)) true) false (ih cs ps Ss v)) h) Ss) ps) cs) cr
noncomputable def rowsD (g : Gd) (p : Pd) (G : ℕ) (Ss : List (List (List ℕ))) : Bool :=
  rowsG false g fun rows => prep g rows fun r => Gd.rec (motive := fun _ => Bool) (fun nds _ _ _ _ _ _ _ =>
    Pd.rec (motive := fun _ => Bool) (fun x x1 pin cuts cs _ _ _ cr fi free kr eF _ _ => chebs false x fun Ts => mc false pin x1 fun shift =>
      fL false (combs Ts cuts) fun ps => rowsAllD r nds Ts shift (freeG x Ts free (nthL ps fi) kr eF G) cr cs ps ([]::Ss) 0) p) g
/-- value of a segment, 9 lists of 24 numbers of 6144 bits -/
noncomputable def segZ (g : Gd) (Hs Hr : List ℕ) (d : ℕ) (p : Pd) (As : List (List ℕ)) (s : Sg) : ℕ :=
  Pd.rec (motive := fun _ => ℕ) (fun _ _ _ _ _ cd _ _ _ _ _ _ _ _ _ =>
    List.rec (motive := fun _ => ℕ) 0 (fun l _ ih => Nat.add (pk 6144 l) (Nat.shiftLeft ih 147456)) (segY g Hs Hr d cd As s)) p
end Pan
