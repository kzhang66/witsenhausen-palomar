/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PCore
public import WitsBenchmark.NatLit
public meta import WitsBenchmark.NatLit
public meta import WitsBenchmark.PCore

@[expose] public section

/-! The panel evaluator: moments of the cells, Gaussian table, packed mass and first moment on the mesh, receiver, row moments,
forces and prices. Definitions only. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace Pan
universe u

/-! ### Moments of one cell -/
/-- data of a cell: centre plus 8100, exponent `sh`, `sh ln 2 2^209` -/
structure Cd where
  c : ℕ
  sh : ℕ
  L : ℕ
/-- a cell after the nodes: 21 moments (scale 2^88), values of the trial, end points, pairs of the nodes -/
inductive Cel | bad | ok (A V : List ℕ) (p0 p1 : ℕ) (sx : List (ℕ × ℕ))
def zeros21 : List ℕ := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def P0c : ℕ := lit% (N0*2^104+60*2^208)
def halfB : ℕ := lit% (B4+N0*2^103-N0*2^103)
noncomputable def moms (QN ln : ℕ) (l : List ℕ) : List Gr → List ℕ :=
  List.rec (motive := fun _ => List Gr → List ℕ) (fun _ => [])
    (fun a _ ih gs => List.rec (motive := fun _ => List ℕ) [] (fun g gs _ => Gr.rec (motive := fun _ => List ℕ) (fun _ _ T4 B4 Tm Cm =>
      red T4 M4 104 [] (Nat.sub (Nat.add a B4) QN) fun a =>
      red Tm M20 120 [] (Nat.sub (Nat.add (Nat.mul a ln) Cm) (Nat.mul N0 (Nat.add a ln))) fun a => a::ih gs) g) gs) l
noncomputable def fL {β : Sort u} (_z : β) (l : List ℕ) (k : List ℕ → β) : β :=
  List.rec (motive := fun _ => List ℕ → (List ℕ → β) → β) (fun acc k => k acc) (fun a _ ih acc k => ih (a::acc) k) l [] fun r =>
  List.rec (motive := fun _ => List ℕ → (List ℕ → β) → β) (fun acc k => k acc) (fun a _ ih acc k => fc a fun a => ih (a::acc) k) r [] k
/-- `QN = N0 ∑ q` -/
noncomputable def cell (nds : List Nd) (QN : ℕ) (Ts : List ℕ) (shift p0 p1 : ℕ) (d : Cd) (cs : List (List ℤ)) : Cel :=
  Cd.rec (motive := fun _ => Cel) (fun c _ L =>
    List.rec (motive := fun _ => Cel) .bad (fun c0 cs _ =>
      comb .bad Ts P0c (Nat.add (Nat.shiftLeft shift 104) (Nat.div (Nat.shiftLeft c 208) 135)) c0 fun v0 =>
      fL .bad (combs Ts cs) fun V =>
      red T4 M4 104 .bad (Nat.sub (Nat.add (Nat.shiftLeft p1 103) B4) (Nat.shiftLeft p0 103)) fun ln =>
      Acc.rec (motive := fun _ => Cel) .bad (fun m sx => fL .bad (moms QN ln m grades) fun A => .ok A (v0::V) p0 p1 sx)
        (nodes (v0::V) p0 p1 L nds zeros21 [])) cs) d
noncomputable def cells (nds : List Nd) (QN : ℕ) (Ts : List ℕ) (shift : ℕ) (cs : List (List (List ℤ))) : List ℕ → List Cd → List Cel :=
  List.rec (motive := fun _ => List ℕ → List Cd → List Cel) (fun _ _ => [])
    (fun c _ ih ps ds => List.rec (motive := fun _ => List Cel) [] (fun p0 ps _ => List.rec (motive := fun _ => List Cel) [] (fun p1 _ _ =>
      List.rec (motive := fun _ => List Cel) [] (fun d ds _ =>
        Cel.rec (motive := fun _ => List Cel) [] (fun A V q0 q1 sx => Cel.ok A V q0 q1 sx::ih ps ds) (cell nds QN Ts shift p0 p1 d c)) ds) ps) ps) cs

/-! ### Gaussian table: digit `n` of row `l` is `exp (-l²/36450) (l/540)^n/n!` -/
/-- scale by a constant -/
noncomputable def mc {β : Sort u} (z : β) (q U : ℕ) (k : ℕ → β) : β :=
  red T4 M4 104 z (Nat.sub (Nat.add (Nat.mul U q) B4) (Nat.mul N0 q)) k
def MP : ℕ := lit% (repF (fun _ => 2^256-2^104) 24)
/-- product of numbers with digits `≥ 0`, coefficients above 23 dropped -/
noncomputable def mp {β : Sort u} (U V : ℕ) (k : ℕ → β) : β := fc (Nat.shiftRight (Nat.land (Nat.mul U V) MP) 104) k
noncomputable def table (q2 : ℕ) (n : ℕ) : ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ) (fun R _ acc => R::acc)
    (fun _ ih R J acc => mp R J fun R' => mp J q2 fun J => ih R' J (R::acc)) n
noncomputable def revL {α : Type} (l : List α) : List α → List α :=
  List.rec (motive := fun _ => List α → List α) (fun a => a) (fun h _ ih a => ih (h::a)) l
inductive PL | mk (n : ℕ) (r : List ℕ)
/-- pack `2^d` slots of 6144 bits from a list -/
noncomputable def build (d : ℕ) : ℕ → List ℕ → PL :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → PL)
    (fun _ l => List.rec (motive := fun _ => PL) (.mk 0 []) (fun h t _ => .mk h t) l)
    (fun _ ih w l => fc (Nat.shiftRight w 1) fun h => PL.rec (motive := fun _ => PL) (fun a r => PL.rec (motive := fun _ => PL)
      (fun b r => fc (Nat.add a (Nat.shiftLeft b h)) fun a => .mk a r) (ih h r)) (ih h l)) d
def LT : ℕ := nat_lit 1600
/-- `2^d` copies of `a` with stride `w` bits, by doubling -/
noncomputable def rept (d : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ a => a) (fun _ ih w a => fc (Nat.add a (Nat.shiftLeft a w)) fun a => ih (Nat.shiftLeft w 1) a) d
/-- the columns of the table without bias, each with stride 6144 bits; and `N0` times the sums of the even and of the odd ones -/
inductive Tb | bad | ok (cols : List ℕ) (we wo : ℕ)
def X1 : ℕ := lit% (2^256-1)
def Y1 : ℕ := lit% (2^6144-1)
noncomputable def cols (G R : ℕ) (n : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ ih s =>
    fc (Nat.land (Nat.shiftRight G s) R) fun a => a::ih (Nat.add s 256)) n
noncomputable def altS (l : List ℕ) : ℕ → ℕ → (ℕ → ℕ → Tb) → Tb :=
  List.rec (motive := fun _ => ℕ → ℕ → (ℕ → ℕ → Tb) → Tb) (fun a b k => k a b) (fun h _ ih a b k => fc (Nat.add a h) fun a => ih b a k) l
noncomputable def tabs (rows : List ℕ) : Tb :=
  PL.rec (motive := fun _ => Tb) (fun G _ => fc G fun G =>
    fc (rept 11 6144 X1) fun R => fL .bad (cols G R 20 0) fun cs =>
    altS cs 0 0 fun e o => fc (Nat.mul e N0) fun e => fc (Nat.mul o N0) fun o => .ok cs e o) (build 11 12582912 rows)

/-! ### Packed sums of one cell -/
/-- `c = centre + 8100`; right side `T, N` as difference of two numbers, left side in the same way (slot `l` is `c-l`);
`T = ∑ w`, `N = ∑ (4 c + 135 ξ) w`, scale `2^192 2^sh` -/
inductive Sd | bad | ok (c sh rTp rTn rNp rNn lTp lTn lNp lNn : ℕ)
noncomputable def prods (cs : List ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Sd) → Sd :=
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → Sd) → Sd) (fun _ a b c d k => k a b c d)
    (fun h _ ih A a b c d k => List.rec (motive := fun _ => Sd) .bad (fun a0 A _ => List.rec (motive := fun _ => Sd) .bad (fun a1 _ _ =>
      fc (Nat.add a (Nat.mul h a0)) fun a => fc (Nat.add c (Nat.mul h a1)) fun c => ih A b a d c k) A) A) cs
def N8 : ℕ := lit% (N0*2^104)
noncomputable def side (we wo c sh : ℕ) (cs A : List ℕ) : Sd :=
  List.rec (motive := fun _ => Sd) .bad (fun a0 A' _ => List.rec (motive := fun _ => Sd) .bad (fun a1 _ _ =>
  prods cs A 0 0 0 0 fun te tt xe xo =>
    fc (Nat.mul 4 c) fun c4 => fc (Nat.add we wo) fun w =>
    fc (Nat.add te tt) fun rp => fc (Nat.add (Nat.mul rp c4) (Nat.mul (Nat.add xe xo) 135)) fun rn => fc (Nat.mul w (Nat.add c4 135)) fun wn =>
    fc (Nat.add te (Nat.add wo N8)) fun lp => fc (Nat.add tt (Nat.add we (Nat.shiftLeft a0 104))) fun lm =>
    fc (Nat.add (Nat.mul lp c4) (Nat.mul (Nat.add xe (Nat.add wo N8)) 135)) fun np =>
    fc (Nat.add (Nat.mul lm c4) (Nat.mul (Nat.add xo (Nat.add we (Nat.shiftLeft a1 104))) 135)) fun nm =>
    .ok c sh rp w rn wn lp lm np nm) A') A
noncomputable def sides (cs : List ℕ) (we wo : ℕ) (l : List Cel) : List Cd → List Sd :=
  List.rec (motive := fun _ => List Cd → List Sd) (fun _ => []) (fun h _ ih ds => List.rec (motive := fun _ => List Sd) [] (fun d ds _ =>
    Cd.rec (motive := fun _ => List Sd) (fun c sh _ => Cel.rec (motive := fun _ => List Sd) [] (fun A _ _ _ _ =>
      Sd.rec (motive := fun _ => List Sd) [] (fun c sh a b d e f g h i => Sd.ok c sh a b d e f g h i::ih ds) (side we wo c sh cs A)) h) d) ds) l

/-! ### Receiver -/
/-- state of the solver: exponent, 7 reciprocals and 9 receiver values, newest in the lowest slot, and the results so far -/
inductive St | bad | ok (e qs bs : ℕ) (out : List (ℕ × ℕ))
def TW : ℕ := lit% (2*N0+2^105)
def M0 : ℕ := lit% takeF 0
/-- shift 124 for the normalised mass -/
def B24 : ℕ := lit% (biasF 124 200)
def T24 : ℕ := lit% (testF 124 200)
def M24 : ℕ := lit% takeF 124
/-- bias of the packed sums, one slot -/
def Bs : ℕ := lit% (repF (fun _ => 2^254) 24)
def Bs2 : ℕ := lit% (repF (fun _ => 2^255) 24)
def R48 : ℕ := lit% rep 1 48
def RF : ℕ := lit% (rep 1 48*2^256)
def Nsq : ℕ := lit% (N0*N0+patF)
/-- range test for a receiver value: `0 ≤ a_0 < 2^16`, `|a_k| < 2^(10-k)` -/
def Bb : ℕ := lit% (repF (fun k => if k = 0 then 2^255-2^124 else 2^255-2^124+2^(114-k)) 24)
def Tbb : ℕ := lit% (repF (fun k => if k = 0 then 2^256-2^120 else 2^256-2^(115-k)) 24)
def Pbb : ℕ := lit% (repF (fun _ => 2^255) 24)
def rpY (n : ℕ) : ℕ := (List.range n).foldl (fun a m => a+N0*2^(6144*m)) 0
def RP7 : ℕ := lit% rpY 7
def RP7u : ℕ := lit% (rpY 7*15)
def RP7d : ℕ := lit% (rpY 7-rpY 7/16)
def MP7 : ℕ := lit% ((List.range 7).foldl (fun a m => a+takeF 0*2^(6144*m)) 0)
def Z8 : ℕ := lit% 2^61440
/-- extrapolation from 7 values -/
noncomputable def ex7 (w : ℕ) : ℕ := Nat.land (Nat.sub
  (Nat.add (Nat.add (Nat.mul w 7) (Nat.mul (Nat.shiftRight w 12288) 35)) (Nat.add (Nat.mul (Nat.shiftRight w 24576) 21) (Nat.add (Nat.shiftRight w 36864) Z8)))
  (Nat.add (Nat.mul (Nat.shiftRight w 6144) 21) (Nat.add (Nat.mul (Nat.shiftRight w 18432) 35) (Nat.mul (Nat.shiftRight w 30720) 7)))) Y1
/-- extrapolation from 9 values -/
noncomputable def ex9 (w : ℕ) : ℕ := Nat.land (Nat.sub
  (Nat.add (Nat.add (Nat.mul w 9) (Nat.mul (Nat.shiftRight w 12288) 84)) (Nat.add (Nat.mul (Nat.shiftRight w 24576) 126)
    (Nat.add (Nat.mul (Nat.shiftRight w 36864) 36) (Nat.add (Nat.shiftRight w 49152) Z8))))
  (Nat.add (Nat.mul (Nat.shiftRight w 6144) 36) (Nat.add (Nat.mul (Nat.shiftRight w 18432) 126) (Nat.add (Nat.mul (Nat.shiftRight w 30720) 84) (Nat.mul (Nat.shiftRight w 43008) 9))))) Y1
def Y7 : ℕ := lit% (2^43008-1)
def Y9 : ℕ := lit% (2^55296-1)
noncomputable def push (w Y x : ℕ) : ℕ := Nat.add (Nat.land (Nat.shiftLeft w 6144) Y) x
/-- multiply the reciprocals by `2^(e-e')`, `|e-e'| ≤ 4` a multiple of 4 -/
noncomputable def rsc (e e' q : ℕ) : ℕ :=
  gd (Nat.beq e e') (gd (Nat.ble e e') (Nat.sub (Nat.shiftLeft q 4) RP7u) (Nat.add (Nat.land (Nat.shiftRight q 4) MP7) RP7d)) q
noncomputable def newQ (T qs : ℕ) (k : ℕ → St) : St := fc (ex7 qs) fun q => mrr .bad T q fun t => mrr .bad q (Nat.sub TW t) k
noncomputable def newB (T N q bs : ℕ) (k : ℕ → St) : St := fc (ex9 bs) fun b => mrr .bad T b fun t =>
  mrr .bad q (Nat.sub (Nat.add t N0) N) fun d => fc (Nat.land (Nat.sub (Nat.add b N0) d) M0) k
/-- all 48 digits of `T b-N` are small -/
noncomputable def small (T N b t : ℕ) : Bool := fc (Nat.shiftLeft R48 t) fun r =>
  Nat.beq (Nat.land (Nat.sub (Nat.add (Nat.add (Nat.mul T b) Nsq) (Nat.add r N8)) (Nat.add (Nat.mul N0 (Nat.add T b)) (Nat.shiftLeft N 104)))
        (Nat.sub RF (Nat.shiftLeft r 1))) PP
noncomputable def range (b : ℕ) : Bool := Nat.beq (Nat.land (Nat.add b Bb) Tbb) Pbb
noncomputable def sq16 (b : ℕ) (k : ℕ → St) : St :=
  red T20 M20 120 .bad (Nat.sub (Nat.add (Nat.mul b b) (Nat.add (Nat.mul N0 N0) B20)) (Nat.mul N0 (Nat.shiftLeft b 1))) k
def R24 : ℕ := lit% rep 1 24
def RF24 : ℕ := lit% (rep 1 24*2^256)
/-- a packed value with digits `T_k+2^255` to the common scale, `T_k 2^m/2^124 = T_k/2^s`: the test `|T_k| < 2^(s+124)` is made on the digits as they
are, before any shift, with the masks `r = 2^(s+124)`, `Mk = 2^256-2 r`, `Me = 2^s (2^125-1)` in each digit -/
noncomputable def lift (s r Mk Me a : ℕ) (k : ℕ → St) : St := fc (Nat.sub (Nat.add a r) Bs) fun E =>
  gd (Nat.beq (Nat.land E Mk) Bs) .bad (fc (Nat.shiftRight (Nat.land E Me) s) k)
noncomputable def expo (a m : ℕ) : ℕ := fc (Nat.shiftRight (Nat.shiftLeft (Nat.sub (Nat.land a X1) (Nat.shiftLeft 1 255)) m) 228) fun x =>
  gd (Nat.beq x 0) (gd (Nat.ble 16 x) m (Nat.sub m 4)) (Nat.add m 4)
noncomputable def finish (T N t e' qs bs : ℕ) (out : List (ℕ × ℕ)) : St :=
  newQ T qs fun q => newB T N q bs fun b => gd (small T N b t) .bad (gd (range b) .bad (sq16 b fun d =>
    fc (push qs Y7 q) fun qs => fc (push bs Y9 b) fun bs => .ok e' qs bs ((b,d)::out)))
/-- one mesh point: `a = T`, `n = N` with bias `2 Bs`; `hm` the exponent of the block, `t0` the tolerance for `m = 0` -/
noncomputable def solve (hm t0 a n : ℕ) (s : St) : St :=
  St.rec (motive := fun _ => St) .bad (fun e qs bs out =>
    fc (expo a (Nat.sub e hm)) fun m => gd (Nat.ble m 124) .bad (fc (Nat.sub 124 m) fun s => fc (Nat.shiftLeft R24 (Nat.add s 124)) fun r =>
    fc (Nat.sub RF24 (Nat.shiftLeft r 1)) fun Mk => fc (Nat.shiftLeft M0 s) fun Me => lift s r Mk Me a fun T => lift s r Mk Me n fun N => fc (Nat.add hm m) fun e' => fc (rsc e e' qs) fun qs =>
      finish T N (Nat.add t0 m) e' qs bs out)) s
noncomputable def stF (s : St) (k : St → St) : St := St.rec (motive := fun _ => St) .bad (fun e qs bs out => k (.ok e qs bs out)) s
noncomputable def halves (h M a b c e : ℕ) (k : ℕ → ℕ → ℕ → ℕ → St) : St :=
  fc (Nat.shiftRight a h) fun a => fc (Nat.shiftRight b h) fun b => fc (Nat.land c M) fun c => fc (Nat.land e M) fun e => k a b c e
/-- `n` mesh points from numbers of `2^d` slots (`w` bits): first two in ascending order, last two in descending order -/
noncomputable def walk (hm t0 d : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → St → St :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → St → St)
    (fun n _ a b c d s => gd (Nat.ble 1 n) s (solve hm t0 (Nat.add a c) (Nat.add b d) s))
    (fun d ih n w a b c e s => gd (Nat.ble 1 n) s
      (fc (Nat.shiftRight w 1) fun h => fc (Nat.pred (Nat.shiftLeft 1 h)) fun M => fc (Nat.shiftLeft 1 d) fun z =>
        stF (halves h M c e a b fun c e a b => ih n h a b c e s) fun s =>
          gd (Nat.ble n z) (halves h M a b c e fun a b c e => ih (Nat.sub n z) h a b c e s) s)) d
/-- a side that is not there -/
def nil : Sd := .ok 0 0 0 0 0 0 0 0 0 0
/-- one block of mesh points `k0 ≤ k < k0+n`: the cells `p, q` on the left contribute with their right sides, `r, s` on the right with
their left sides; `hm` common exponent, `t0` tolerance -/
structure Bk where
  k0 : ℕ
  n : ℕ
  hm : ℕ
  t0 : ℕ
/-- right side of a cell from slot `k0-c` on, `n` slots, times `2^(hm-sh)` -/
noncomputable def cutR (M k0 hm c sh a : ℕ) : ℕ := Nat.shiftLeft (Nat.land (Nat.shiftRight a (Nat.mul 6144 (Nat.sub k0 c))) M) (Nat.sub hm sh)
/-- left side in descending order: the slot of `k0` becomes slot `2047`, i.e. slot `c-k` goes to `2047-(k-k0)` -/
noncomputable def cutL (M k0 hm c sh a : ℕ) : ℕ :=
  gd (Nat.ble (Nat.sub c k0) 2047) (Nat.shiftLeft (Nat.land (Nat.shiftRight a (Nat.mul 6144 (Nat.sub (Nat.sub c k0) 2047))) M) (Nat.sub hm sh))
    (Nat.shiftLeft (Nat.land (Nat.shiftLeft a (Nat.mul 6144 (Nat.sub 2047 (Nat.sub c k0)))) M) (Nat.sub hm sh))
/-- `Bs` in 2048 slots -/
noncomputable def bias2048 : ℕ := rept 11 6144 Bs
noncomputable def block (M Bi : ℕ) (b : Bk) (p q r s : Sd) (st : St) : St :=
  Bk.rec (motive := fun _ => St) (fun k0 n hm t0 =>
  Sd.rec (motive := fun _ => St) .bad (fun pc ps pa pb pd pe _ _ _ _ => Sd.rec (motive := fun _ => St) .bad (fun qc qs qa qb qd qe _ _ _ _ =>
  Sd.rec (motive := fun _ => St) .bad (fun rc rs _ _ _ _ ra rb rd re => Sd.rec (motive := fun _ => St) .bad (fun sc ss _ _ _ _ sa sb sd se =>
    fc (Nat.sub (Nat.add (Nat.add (cutR M k0 hm pc ps pa) (cutR M k0 hm qc qs qa)) Bi) (Nat.add (cutR M k0 hm pc ps pb) (cutR M k0 hm qc qs qb))) fun a =>
    fc (Nat.sub (Nat.add (Nat.add (cutR M k0 hm pc ps pd) (cutR M k0 hm qc qs qd)) Bi) (Nat.add (cutR M k0 hm pc ps pe) (cutR M k0 hm qc qs qe))) fun b =>
    fc (Nat.sub (Nat.add (Nat.add (cutL M k0 hm rc rs ra) (cutL M k0 hm sc ss sa)) Bi) (Nat.add (cutL M k0 hm rc rs rb) (cutL M k0 hm sc ss sb))) fun c =>
    fc (Nat.sub (Nat.add (Nat.add (cutL M k0 hm rc rs rd) (cutL M k0 hm sc ss sd)) Bi) (Nat.add (cutL M k0 hm rc rs re) (cutL M k0 hm sc ss se))) fun d =>
    walk hm t0 11 n 12582912 a b c d st) s) r) q) p) b
noncomputable def blocks (M Bi : ℕ) (bs : List (Bk × Bk)) : List Sd → St → St :=
  List.rec (motive := fun _ => List Sd → St → St) (fun _ st => st) (fun b _ ih l st =>
    List.rec (motive := fun _ => St) .bad (fun p l _ => List.rec (motive := fun _ => St) .bad (fun q l' _ =>
    List.rec (motive := fun _ => St) .bad (fun r m _ => List.rec (motive := fun _ => St) .bad (fun s _ _ =>
      Prod.rec (motive := fun _ => St) (fun b b' => stF (block M Bi b p q r s st) fun st => stF (block M Bi b' p q r s st) fun st => ih l st) b) m) l') l) l) bs

/-! ### Row moments -/
def SpE : ℕ := lit% ((List.range 10).foldl (fun a m => a+2^(5632*m)) 0)
def MY : ℕ := lit% ((List.range 10).foldl (fun a m => a+(2^256-1)*2^(6144*m)) 0)
/-- even and odd digits of a table row with stride 6144 bits -/
noncomputable def split {β : Sort u} (R : ℕ) (k : ℕ → ℕ → β) : β :=
  fc (Nat.land (Nat.mul SpE R) MY) fun E => fc (Nat.land (Nat.mul SpE (Nat.shiftRight R 256)) MY) fun O => k E O
/-- rows `1 ≤ l ≤ n` and their sums -/
inductive Rw | mk (l : List (ℕ × ℕ)) (e o : ℕ)
noncomputable def rowsOf (n : ℕ) : List ℕ → List (ℕ × ℕ) → ℕ → ℕ → Rw :=
  Nat.rec (motive := fun _ => List ℕ → List (ℕ × ℕ) → ℕ → ℕ → Rw) (fun _ acc e o => .mk (revL acc []) e o)
    (fun _ ih l acc e o => List.rec (motive := fun _ => Rw) (.mk [] 0 0) (fun R l _ => split R fun E O =>
      fc (Nat.add e E) fun e => fc (Nat.add o O) fun o => ih l ((E,O)::acc) e o) l) n
def NN : ℕ := lit% (2*N0)
noncomputable def rsum {β : Sort u} (z : β) (rows : List (ℕ × ℕ)) : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → β) → β :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → β) → β) (fun _ _ a b c d k => k a b c d)
    (fun r _ ih R L a b c d k => Prod.rec (motive := fun _ => β) (fun E O =>
      List.rec (motive := fun _ => β) z (fun p R _ => List.rec (motive := fun _ => β) z (fun q L _ =>
        Prod.rec (motive := fun _ => β) (fun b1 d1 => Prod.rec (motive := fun _ => β) (fun b2 d2 =>
          fc (Nat.add a (Nat.mul E (Nat.add b1 b2))) fun a => fc (Nat.add b (Nat.mul O (Nat.sub (Nat.add b1 NN) b2))) fun b =>
          fc (Nat.add c (Nat.mul E (Nat.add d1 d2))) fun c => fc (Nat.add d (Nat.mul O (Nat.sub (Nat.add d1 NN) d2))) fun d =>
          ih R L a b c d k) q) p) L) R) r) rows
/-- ten slots with the bias of a reduction by 120 bits -/
def B20Y : ℕ := lit% ((List.range 10).foldl (fun a m => a+(B20%2^6144)*2^(6144*m)) 0)
def B20H : ℕ := lit% (B20-B20%2^6144)
/-- the twenty moments from the even and the odd part, highest first -/
noncomputable def momL (n : ℕ) : ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ) (fun _ _ acc => acc)
    (fun _ ih a b acc => red T20 M20 120 [] (Nat.add (Nat.land a Y1) B20H) fun x => fc (Nat.shiftRight a 6144) fun a => ih b a (x::acc)) n
def K1 : ℕ := lit% (2^120/540)
def K2a : ℕ := lit% (2^136/540^2)
def K2b : ℕ := lit% (2^121/540^2)
def K2c : ℕ := lit% (2^104/540^2)
def K1c : ℕ := lit% (2^104/540)
def BK1 : ℕ := lit% (B4-N0*(2^120/540))
def BK2 : ℕ := lit% (B4-N0*(2^136/540^2))
/-- moments of `b' = b/540-c/135-60` and of its square from those of `b` and `b²`; `x = 4 c`; lists `b, d, Z` (highest first) to the reversed lists -/
noncomputable def cent (x : ℕ) (bs : List ℕ) : List ℕ → List ℕ → List ℕ → List ℕ → (List ℕ → List ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List ℕ → List ℕ → List ℕ → List ℕ → (List ℕ → List ℕ → Bool) → Bool) (fun _ _ B D k => k B D)
    (fun b _ ih ds zs B D k => List.rec (motive := fun _ => Bool) false (fun d ds _ => List.rec (motive := fun _ => Bool) false (fun z zs _ =>
      fc (Nat.mul x z) fun xz => red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul b K1) BK1) (Nat.mul xz K1c)) fun b' =>
      fc (Nat.mul x K2b) fun xk => red T4 M4 104 false (Nat.sub (Nat.add (Nat.add (Nat.mul d K2a) BK2) (Nat.add (Nat.mul (Nat.mul xz x) K2c) (Nat.mul N0 xk)))
        (Nat.mul b xk)) fun d' => ih ds zs (b'::B) (d'::D) k) zs) ds) bs
/-- constants of the row polynomials for degree `n`: `(16 n+16) Z_{n-1}`, `Z_{n-3}`, `Z_{n-2}`, `n+1` -/
structure Pc where
  p : ℕ
  m : ℕ
  q : ℕ
  n : ℕ
/-- `2^104/(128·135·sqrt(2π))` and `2^104/(16·135·sqrt(2π))`, rounded down -/
structure Kc where
  f : ℕ
  c : ℕ
noncomputable def polys (K : Kc) (cs : List Pc) : List ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → List ℕ → (List ℕ → List ℕ → Bool) → Bool :=
  Kc.rec (motive := fun _ => List ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → List ℕ → (List ℕ → List ℕ → Bool) → Bool) (fun f c =>
  List.rec (motive := fun _ => List ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → List ℕ → (List ℕ → List ℕ → Bool) → Bool) (fun _ _ _ _ _ _ F C k => k F C)
    (fun h _ ih bs b1 b2 ds d0 d1 F C k => Pc.rec (motive := fun _ => Bool) (fun zp zm zq n =>
      List.rec (motive := fun _ => Bool) false (fun b bs _ => List.rec (motive := fun _ => Bool) false (fun d ds _ =>
        fc (Nat.mul 128 n) fun n1 => 
        red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul 8 b2) (Nat.mul d (Nat.shiftLeft n1 1))) (Nat.mul N0 (Nat.add n1 16))) zp) f) B4)
          (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul b n1) (Nat.mul 16 d1)) (Nat.mul N0 (Nat.add (Nat.shiftLeft n1 1) 8))) zm) f)) fun x =>
        red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul 16 d0) (Nat.shiftLeft N0 3)) zq) c) B4)
          (Nat.mul (Nat.add (Nat.mul 8 b1) (Nat.shiftLeft N0 4)) c)) fun y => ih bs b b1 ds d d0 (x::F) (y::C) k) ds) bs) h) cs) K

/-! ### Forces and prices -/
def CH : ℕ := lit% (N0*N0+B2w-N0*2^102)
/-- Horner's rule in `4 s` -/
noncomputable def horn (s : ℕ) (P : List ℕ) : ℕ → (ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (ℕ → Bool) → Bool) (fun h k => k h)
    (fun p _ ih h k => red T2w M2 102 false (Nat.sub (Nat.add (Nat.add (Nat.mul h s) CH) (Nat.shiftLeft p 102)) (Nat.mul N0 (Nat.add h s))) fun h => ih h k) P
def expS (n : ℕ) : List ℕ := (List.range n).reverse.map fun k => B4+(2^104/(2^k*Nat.factorial k))*2^104-N0*N0
def expH : List ℕ := [lit% (expS 9)[0]!,lit% (expS 9)[1]!,lit% (expS 9)[2]!,lit% (expS 9)[3]!,lit% (expS 9)[4]!,lit% (expS 9)[5]!,
  lit% (expS 9)[6]!,lit% (expS 9)[7]!,lit% (expS 9)[8]!]
def exp9 : ℕ := lit% (N0+2^104/(2^9*Nat.factorial 9))
def K25 : ℕ := lit% (2^104/25)
def K125 : ℕ := lit% (2^104/25*5)
def KC25 : ℕ := lit% (2^208/3375)
def CF : ℕ := lit% (N0*N0+B4w+3*N0*(2^104/25)-60*2^208/25)
def K5 : ℕ := lit% (2^104/5)
def KC5 : ℕ := lit% (2^208/675)
def CV : ℕ := lit% (B4+3*N0*(2^104/5)-60*2^208/5)
def CP : ℕ := lit% (2*(N0*N0)+B4w)
/-- sum of the absolute values of the coefficients at most `e` -/
noncomputable def norm1 (e : ℕ) (U : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ a => Nat.ble a e)
    (fun _ ih U a => fc (Nat.land U X1) fun d => fc (Nat.add a (Nat.add (Nat.sub d (nat_lit 21267647932558653966460912964485513216)) (Nat.sub (nat_lit 21267647932558653966460912964485513216) d))) fun a =>
      fc (Nat.shiftRight U 256) fun U => ih U a) 24 U 0
/-- value of the row at one point: density factor times polynomial -/
noncomputable def bell (P : List ℕ) (s : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  mr false s s fun a => hexp false a expH exp9 fun e => horn s P N0 fun h => k h e
noncomputable def forceT (P : List ℕ) (shift c s X : ℕ) (k : ℕ → Bool) : Bool :=
  bell P s fun h e => red T4w M4 104 false (Nat.sub (Nat.add (Nat.add (Nat.mul h e) (Nat.mul (Nat.add s shift) K25)) (Nat.add (Nat.mul KC25 c) CF))
    (Nat.add (Nat.mul N0 (Nat.add h e)) (Nat.mul X K125))) k
noncomputable def priceT (Q : List ℕ) (shift c s X : ℕ) (k : ℕ → Bool) : Bool :=
  bell Q s fun h e => red T4 M4 104 false (Nat.sub (Nat.add (Nat.mul (Nat.add s shift) K5) (Nat.add (Nat.mul KC5 c) CV)) (Nat.shiftLeft X 104)) fun v =>
    red T4w M4 104 false (Nat.sub (Nat.add (Nat.add (Nat.mul h e) (Nat.mul v v)) CP) (Nat.mul N0 (Nat.add (Nat.add h e) (Nat.shiftLeft v 1)))) k
noncomputable def allF (P : List ℕ) (shift c e : ℕ) (l : List (ℕ × ℕ)) : Bool → Bool :=
  List.rec (motive := fun _ => Bool → Bool) (fun b => b)
    (fun p _ ih b => Prod.rec (motive := fun _ => Bool) (fun s X => forceT P shift c s X fun F => gd (norm1 e F) false (ih b)) p) l
noncomputable def allS (P V : List ℕ) (p0 p1 shift c e : ℕ) (l : List Nd) : Bool → Bool :=
  List.rec (motive := fun _ => Bool → Bool) (fun b => b)
    (fun n _ ih b => site false V p0 p1 n fun s X => forceT P shift c s X fun F => gd (norm1 e F) false (ih b)) l
/-- what the row stage needs: rows with sums, `Z` (highest first), polynomial constants, strip points, end points, bounds -/
structure Rs where
  rows : List (ℕ × ℕ)
  e0 : ℕ
  ke : ℕ
  ko : ℕ
  zs : List ℕ
  pc : List Pc
  kc : Kc
  sp : List Nd
  le : Nd
  ri : Nd
/-- the row stage of one cell; `R, L` the receiver to the right and to the left of the centre -/
noncomputable def rowCell (r : Rs) (shift c eN eS : ℕ) (st : Bool) (C : Cel) (b0 : ℕ × ℕ) (R L : List (ℕ × ℕ)) (k : ℕ → ℕ → Bool) : Bool :=
  Rs.rec (motive := fun _ => Bool) (fun rows e0 ke ko zs pc kc sp le ri => Cel.rec (motive := fun _ => Bool) false (fun _ V p0 p1 sx =>
    Prod.rec (motive := fun _ => Bool) (fun bb dd =>
    fc (Nat.mul e0 bb) fun i0 => fc (Nat.mul e0 dd) fun i1 =>
    rsum false rows R L i0 0 i1 0 fun a b c' d =>
    fc (Nat.sub (Nat.add a B20Y) ke) fun a => fc (Nat.sub (Nat.add b B20Y) ko) fun b =>
    fc (Nat.sub (Nat.add c' B20Y) ke) fun c' => fc (Nat.sub (Nat.add d B20Y) ko) fun d =>
    fL false (momL 20 a b []) fun ms => fL false (momL 20 c' d []) fun ds =>
    fc (Nat.mul 4 c) fun x => cent x ms ds zs [] [] fun B D =>
    List.rec (motive := fun _ => Bool) false (fun d0 D' _ =>
    polys kc pc B N0 N0 (revL (revL D' []) [N0]) d0 N0 [] [] fun P Q =>
    gd (allF P shift c eN sx true) false
    (gd (gd st true (allS P V p0 p1 shift c eS sp true)) false
    (site false V p0 p1 le fun s X => priceT Q shift c s X fun u => site false V p0 p1 ri fun s X => priceT Q shift c s X fun v => k u v))) D) b0) C) r

/-! ### All cells -/
noncomputable def move {β : Sort u} (n : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) → (List (ℕ × ℕ) → List (ℕ × ℕ) → β) → β :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ) → List (ℕ × ℕ) → (List (ℕ × ℕ) → List (ℕ × ℕ) → β) → β) (fun D A k => k D A)
    (fun _ ih D A k => List.rec (motive := fun _ => β) (k [] A) (fun h t _ => ih t (h::A) k) D) n
/-- per cell, last cell first: centre, steps from the previous centre, bounds for the nodes and the strip, strip wanted, bound for the jump on its right -/
structure Cr where
  c : ℕ
  n : ℕ
  eN : ℕ
  eS : ℕ
  st : Bool
  eJ : ℕ
noncomputable def rowAll (r : Rs) (shift : ℕ) (free : ℕ → Bool) (cs : List Cr) : List Cel → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool :=
  List.rec (motive := fun _ => List Cel → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool) (fun _ _ _ _ => true)
    (fun h _ ih Cs u D A => List.rec (motive := fun _ => Bool) false (fun C Cs _ => Cr.rec (motive := fun _ => Bool) (fun c n eN eS st eJ =>
      move n D A fun D A => List.rec (motive := fun _ => Bool) false (fun b0 L _ =>
        rowCell r shift c eN eS st C b0 A L fun u' v => fc (Nat.sub (Nat.add v N0) u) fun J =>
          gd (gd (Nat.beq eJ 0) (norm1 eJ J) (gd (Nat.beq u 0) (free J) true)) false (ih Cs u' D A)) D) h) Cs) cs
/-- derivatives of the Chebyshev polynomials -/
def CE : ℕ := lit% (2*(N0*N0)+B4w-N0*2^104)
noncomputable def ders (x : ℕ) (Ts : List ℕ) : ℕ → ℕ → List ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ) (fun _ _ acc => revL acc [])
    (fun T _ ih d1 d0 acc => red T4w M4 104 [] (Nat.sub (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul x d1) (Nat.shiftLeft T 104)) 1) CE)
      (Nat.add (Nat.mul N0 (Nat.shiftLeft (Nat.add x d1) 1)) (Nat.shiftLeft d0 104))) fun d => ih d d1 (d::acc)) Ts
noncomputable def digI (n : ℕ) : ℕ → List ℤ → List ℤ :=
  Nat.rec (motive := fun _ => ℕ → List ℤ → List ℤ) (fun _ acc => acc) (fun _ ih U acc => fc (Nat.land U X1) fun d => fc (Nat.shiftRight U 256) fun U =>
    ih U (gd (Nat.ble (nat_lit 21267647932558653966460912964485513216) d) (Int.negOfNat (Nat.sub (nat_lit 21267647932558653966460912964485513216) d)) (Int.ofNat (Nat.sub d (nat_lit 21267647932558653966460912964485513216)))::acc)) n
noncomputable def seqI {β : Sort u} (z : ℤ) (k : ℤ → β) : β :=
  Int.rec (motive := fun _ => β) (fun n => fc n fun n => k (Int.ofNat n)) (fun n => fc n fun n => k (Int.negSucc n)) z
/-- value at `v/2^80` of the polynomial with coefficients `l`, highest first -/
noncomputable def evI (v : ℤ) (l : List ℤ) : ℤ → (ℤ → Bool) → Bool :=
  List.rec (motive := fun _ => ℤ → (ℤ → Bool) → Bool) (fun h k => k h) (fun a _ ih h k => seqI (Int.add (Int.shiftRight (Int.mul h v) 80) a) fun h => ih h k) l
noncomputable def evAll (e : ℕ) (l : List ℤ) (vs : List ℤ) : List ℤ → Bool :=
  List.rec (motive := fun _ => List ℤ → Bool) (fun _ => true) (fun v _ ih gs => List.rec (motive := fun _ => Bool) false (fun g gs _ =>
    evI v l 0 fun h => gd (Nat.ble (Int.natAbs (Int.sub h (Int.mul g 1099511627776))) e) false (ih gs)) gs) vs
/-- the free cut: density times velocity times jump against the goals -/
noncomputable def freeCut (x : ℕ) (Ts : List ℕ) (cut : List ℤ) (p kr e : ℕ) (vs gs : List ℤ) (J : ℕ) : Bool :=
  fL false (N0::one::ders x (List.rec (motive := fun _ => List ℕ) [] (fun _ t _ => t) Ts) one N0 []) fun Ds => comb false Ds 0 0 cut fun w =>
  mc false K5 p fun p => arg false 0 p N0 fun a => hexp false a expL exp12 fun h => sqs false 10 h fun d =>
  mrw false d w fun f => mrw false f J fun f => mc false kr f fun f => evAll e (digI 24 f []) vs gs

/-- data of a panel -/
structure Pd where
  x : ℕ
  x1 : ℕ
  pin : ℕ
  cuts : List (List ℤ)
  cells : List (List (List ℤ))
  cd : List Cd
  bk : List (Bk × Bk)
  st : St
  cr : List Cr
  fi : ℕ
  free : List ℤ
  kr : ℕ
  eF : ℕ
  vs : List ℤ
  gs : List ℤ
/-- common data -/
structure Gd where
  nds : List Nd
  QN : ℕ
  J : ℕ
  q2 : ℕ
  kc : Kc
  sp : List Nd
  le : Nd
  ri : Nd
def LR : ℕ := nat_lit 1361
/-- the even digits of `z`, with zeros between, highest first; and the constants of the polynomials -/
noncomputable def zeds (n : ℕ) : ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → List ℕ) (fun _ acc => acc) (fun _ ih z acc =>
    fc (Nat.land z X1) fun d => fc (Nat.shiftRight z 6144) fun z => ih z (0::d::acc)) n
noncomputable def pcs (zs : List ℕ) : ℕ → ℕ → ℕ → ℕ → List Pc :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → List Pc) (fun _ _ _ _ => []) (fun z _ ih n a b c =>
    fc (Nat.mul a (Nat.shiftLeft (Nat.succ n) 4)) fun p => fc (Nat.succ n) fun n => Pc.mk p c b n::ih n z a b) zs
noncomputable def prep (g : Gd) (rows : List ℕ) (k : Rs → Bool) : Bool :=
  Gd.rec (motive := fun _ => Bool) (fun _ _ _ _ kc sp le ri => List.rec (motive := fun _ => Bool) false (fun R0 rows _ => split R0 fun E0 _ =>
    Rw.rec (motive := fun _ => Bool) (fun l e o => fc (Nat.add E0 (Nat.shiftLeft e 1)) fun ze => fc (Nat.mul ze N0) fun ke => fc (Nat.mul o NN) fun ko =>
      fL false (zeds 10 ze []) fun zs => k ⟨l,E0,ke,ko,zs,pcs (revL zs []) 0 0 0 0,kc,sp,le,ri⟩) (rowsOf LR rows [] 0 0)) rows) g
noncomputable def nthL (l : List ℕ) (n : ℕ) : ℕ := Nat.rec (motive := fun _ => List ℕ → ℕ) (fun l => List.rec (motive := fun _ => ℕ) 0 (fun h _ _ => h) l)
  (fun _ ih l => List.rec (motive := fun _ => ℕ) 0 (fun _ t _ => ih t) l) n l
noncomputable def rowsT (g : Gd) (k : List ℕ → Bool) : Bool :=
  Gd.rec (motive := fun _ => Bool) (fun _ _ J q2 _ _ _ _ => fL false (revL (table q2 LT (nat_lit 20282409603651670423947251286016) J []) []) k) g
noncomputable def coef (g : Gd) (p : Pd) (k : ℕ → List ℕ → List ℕ → List Cel → Bool) : Bool :=
  Gd.rec (motive := fun _ => Bool) (fun nds QN _ _ _ _ _ _ => Pd.rec (motive := fun _ => Bool) (fun x x1 pin cuts cs cd _ _ _ _ _ _ _ _ _ =>
    chebs false x fun Ts => mc false pin x1 fun shift =>
    fL false (combs Ts cuts) fun ps => k shift Ts ps (cells nds QN Ts shift cs ps cd)) p) g
noncomputable def forceC (l : List Cel) (k : List Cel → Bool) : Bool :=
  List.rec (motive := fun _ => List Cel → (List Cel → Bool) → Bool) (fun acc k => k (revL acc []))
    (fun h _ ih acc k => Cel.rec (motive := fun _ => Bool) false (fun A V a b s => ih (Cel.ok A V a b s::acc) k) h) l [] k
noncomputable def forceS (l : List Sd) (k : List Sd → Bool) : Bool :=
  List.rec (motive := fun _ => List Sd → (List Sd → Bool) → Bool) (fun acc k => k (revL acc []))
    (fun h _ ih acc k => Sd.rec (motive := fun _ => Bool) false (fun a b c d e f g h i j => ih (Sd.ok a b c d e f g h i j::acc) k) h) l [] k
noncomputable def receiver (rows : List ℕ) (cd : List Cd) (bk : List (Bk × Bk)) (st : St) (Cs : List Cel) (k : List (ℕ × ℕ) → Bool) : Bool :=
  Tb.rec (motive := fun _ => Bool) false (fun cs we wo => forceS (sides cs we wo Cs cd) fun S =>
    fc (Nat.pred (Nat.shiftLeft 1 12582912)) fun M => fc bias2048 fun Bi =>
    St.rec (motive := fun _ => Bool) false (fun _ _ _ out => k out) (blocks M Bi bk (nil::nil::revL (revL S []) [nil,nil]) st)) (tabs rows)
noncomputable def outputs (g : Gd) (p : Pd) (rows : List ℕ) (shift : ℕ) (Ts ps : List ℕ) (Cs : List Cel) (out : List (ℕ × ℕ)) : Bool :=
  Pd.rec (motive := fun _ => Bool) (fun x _ _ _ _ _ _ _ cr fi free kr eF vs gs => prep g rows fun r =>
    rowAll r shift (freeCut x Ts free (nthL ps fi) kr eF vs gs) cr (revL Cs []) 0 out []) p
/-- the whole panel -/
noncomputable def panel (g : Gd) (p : Pd) : Bool :=
  rowsT g fun rows => coef g p fun shift Ts ps Cs => forceC Cs fun Cs =>
    Pd.rec (motive := fun _ => Bool) (fun _ _ _ _ _ cd bk st _ _ _ _ _ _ _ => receiver rows cd bk st Cs fun out => outputs g p rows shift Ts ps Cs out) p
end Pan
