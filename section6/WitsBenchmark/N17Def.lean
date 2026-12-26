/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.K17Row_M

@[expose] public section

/-! Fast E.17: one box of the certificate in natural numbers with cut-off subtraction, for the kernel. The state of a box is
`g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂`: gap, offset (with bias `2^36`), left and right distance, left and right cell.
Every word of a plan does one thing: finish, split the gap, split the offset, or cut the offset by one of four bounds.
A failed test only makes a bound useless. Soundness is proved in the modules `N17Fr*`. -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
open Col (seqN seqN_eq BT colV)
open Risk (RT)
open Red (gA gB find)
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:70 " /' " => Nat.div
local infixl:75 " >>' " => Nat.shiftRight
local infixl:60 " &' " => Nat.land
local notation "mx(" a ", " b ")" => Nat.add a (Nat.sub b a)
local notation "mn(" a ", " b ")" => Nat.sub a (Nat.sub a b)

/-! ### Survival function -/
/-- Both columns of the source table. -/
def entW (k : ℕ) : ℕ := seqN (k /' 128) fun q =>
  (Src.chunk q >>' (228 *' (Nat.mod k 128))) &' 431359146674410236714672241392314090778194310760649159697657763987455
def tl₂ (d w r : ℕ) : ℕ := ((d +' 137216400802480) -' ((d /' 8388608) +' 1)) -' (((r *' ((w +' (w /' 67108864)) +' 1)) +' 1999) /' 2000)
def tl₁ (E r : ℕ) : ℕ := tl₂ (8134473822189166639563769104686872 -' (E >>' 112)) (E &' 5192296858534827628530496329220095) r
def tlN (m : ℕ) : ℕ := tl₁ (entW (m /' 5)) (Nat.mod m 5)
def th₃ (d w r Y Q : ℕ) : ℕ := ((d +' (d /' 8388608)) +' 137217579779831) -' ((r *' (((w *' ((48000000000000000000000000 +' (600000000 *' Q)) -'
  ((240000000000000000 *' Y) +' (Y *' Q)))) /' 48000000000000000000000000) -' ((w /' 67108864) +' 1))) /' 2000)
def th₂ (d w r Y : ℕ) : ℕ := th₃ d w r Y (Y *' Y)
def th₁ (E n r : ℕ) : ℕ := th₂ (8134473822189166639563769104686872 -' (E >>' 112)) (E &' 5192296858534827628530496329220095) r (r *' ((10 *' n) +' r))
def thN (m : ℕ) : ℕ := th₁ (entW (m /' 5)) (m /' 5) (Nat.mod m 5)
def qlP (m : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) 0 (tlN m) (Nat.ble m 92805)
def qhP (m : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) (thN 92805) (thN m) (Nat.ble m 92805)
/-- Index with bias `131072`. -/
def qlB (k : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) (16268947644851398842265889446024042 -' qhP (131072 -' k)) (qlP (k -' 131072)) (Nat.ble 131072 k)
def qhB (k : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) (16268947644851398842291782391998185 -' qlP (131072 -' k)) (qhP (k -' 131072)) (Nat.ble 131072 k)

/-! ### One source interval, the target and the plan -/
structure FN where
  T : BT
  H : RT
  L : RT
  P : ℕ
  ca : ℕ
  cr : ℕ
  cx : ℕ
  cy : ℕ
  l₁ : ℕ
  l₂ : ℕ
  r₁ : ℕ
  r₂ : ℕ
  a₁ : ℕ
  a₂ : ℕ
  b₁ : ℕ
  b₂ : ℕ
  Qa : ℕ
  Qb : ℕ
  Qc : ℕ
  Qd : ℕ
  P₁ : ℕ
  P₂ : ℕ
  t₁ : ℕ
  t₂ : ℕ
  Bm : ℕ
  sl : ℕ
  sr : ℕ
  E : ℕ
  q₁ : ℕ
  q₂ : ℕ
  q₃ : ℕ
  j₁ : ℕ
  j₂ : ℕ
  el : ℕ
  eh : ℕ
  wl : ℕ
  wh : ℕ
  vL : ℕ
  vR : ℕ
  i₁ : ℕ
  w₁ : ℕ
  J₁ : ℕ
  i₂ : ℕ
  w₂ : ℕ
  J₂ : ℕ
  m₁ : ℕ
  m₂ : ℕ
  m₃ : ℕ
  m₄ : ℕ
/-- The target. -/
structure WN where
  g₁ : ℕ
  g₂ : ℕ
  o₁ : ℕ
  o₂ : ℕ
  d₁ : ℕ
  d₂ : ℕ
  e₁ : ℕ
  e₂ : ℕ
  L₁ : ℕ
  L₂ : ℕ
  R₁ : ℕ
  R₂ : ℕ
variable (C : FN) (W : WN)

/-! ### Losses, per grid point `4194304*j` of the gap -/
def kapN (d : ℕ) : ℕ := Red.kapE (mn((d /' 32768000) -' 188, 812))
def extN (d : ℕ) : ℕ := Red.extE (mn((d /' 32768000) -' 537, 463))
def farN (d : ℕ) : ℕ := Red.farE (mn((d /' 32768000) -' 537, 463))
def capN (d : ℕ) : ℕ := Red.capE (mn((d /' 32768000) -' 268, 732))
def sepN (g s : ℕ) : ℕ := mx(17616076800, g +' s)
def lsA₁ (g : ℕ) : ℕ := (1000 *' kapN (mx(C.j₁, g -' C.j₂) -' 545259520)) +' (1451 *' capN g)
def lsA (j : ℕ) : ℕ := lsA₁ C (4194304 *' j)
def mnE (a b : ℕ) : ℕ := mn(a, b)
def lsB₁ (g : ℕ) : ℕ := (((C.E *' extN (mnE (sepN g C.sl) (sepN g C.sr))) +' 1208925819614629174706175) /' 1208925819614629174706176) +' 2
def lsB (j : ℕ) : ℕ := lsB₁ C (4194304 *' j)
def hsA (j : ℕ) : ℕ := 25 *' kapN ((4194304 *' j) -' 2642411520)
def far₁ (q d : ℕ) : ℕ := ((q *' farN d) +' 1208925819614629174706175) /' 1208925819614629174706176
def hsB₁ (A B : ℕ) : ℕ := ((far₁ C.q₁ A +' far₁ C.q₂ (A +' 8808038400)) +' far₁ C.q₃ B) +' 2
def hsB (j : ℕ) : ℕ := hsB₁ C (sepN (4194304 *' j) C.sl) (sepN (4194304 *' j) C.sr)

/-! ### Columns, per entry `e` -/
/-- The block of the entry. -/
def blk (e : ℕ) : BT := seqN (e >>' 8) fun r => find C.T r
/-- Smallest and largest gap of the entry; the last one is positive if the nodes `n`, `n+1` are not in the block. -/
def gLo (e : ℕ) : ℕ := BT.rec (motive := fun _ => ℕ) (fun R G _ _ _ => 2097152 *' (G -' R)) (fun _ _ _ _ _ => 0) (blk C e)
def gHi (e : ℕ) : ℕ := BT.rec (motive := fun _ => ℕ) (fun R G _ _ _ => 2097152 *' (G +' R)) (fun _ _ _ _ _ => 0) (blk C e)
def bad₁ (R G n₀ k n : ℕ) : ℕ := ((n₀ -' n) +' ((n +' 2) -' (n₀ +' k))) +' ((n -' 179) +' (R -' G))
def bad (e : ℕ) : ℕ := BT.rec (motive := fun _ => ℕ) (fun R G n₀ _ k => bad₁ R G n₀ k (e &' 255)) (fun _ _ _ _ _ => 1) (blk C e)
/-- Column of the node `e%256+i`. -/
def colE (e i : ℕ) : ℕ := BT.rec (motive := fun _ => ℕ) (fun _ _ n₀ V _ => colV V (((e &' 255) +' i) -' n₀)) (fun _ _ _ _ _ => 0) (blk C e)
def fd (v j : ℕ) : ℕ := (v >>' (48 *' j)) &' 281474976710655
def ce₁ (a d : ℕ) : ℕ := (a +' Nat.pred d) /' d
/-- `floor` and `roof` with the bias `8388608000*2^40`. -/
def fl₂ (x₀ x₂ x₄ x₆ : ℕ) : ℕ :=
  ((((9223372036854775808000 +' x₀) +' ((C.a₁ *' (x₂ -' 140737488355328)) /' 2097152000)) +' ((C.b₁ *' (x₄ -' 140737488355328)) /' 2097152000))) -'
  (((140737488355328 +' (((C.a₂ *' (140737488355328 -' x₂)) +' 2097151999) /' 2097152000)) +' (((C.b₂ *' (140737488355328 -' x₄)) +' 2097151999) /' 2097152000))
    +' (((4 *' (x₆ -' 140737488355328)) +' 9999) /' 10000))
def fl₁ (v : ℕ) : ℕ := fl₂ C (fd v 0) (fd v 2) (fd v 4) (fd v 6)
def flE (e i : ℕ) : ℕ := fl₁ C (colE C e i)
def ro₂ (x₁ x₃ x₅ x₆ : ℕ) : ℕ :=
  ((((9223372036854775808000 +' x₁) +' (((C.a₂ *' (x₃ -' 140737488355328)) +' 2097151999) /' 2097152000)) +' (((C.b₂ *' (x₅ -' 140737488355328)) +' 2097151999) /' 2097152000))
    +' (((4 *' (x₆ -' 140737488355328)) +' 9999) /' 10000)) -'
  ((140737488355328 +' ((C.a₁ *' (140737488355328 -' x₃)) /' 2097152000)) +' ((C.b₁ *' (140737488355328 -' x₅)) /' 2097152000))
def ro₁ (v : ℕ) : ℕ := ro₂ C (fd v 1) (fd v 3) (fd v 5) (fd v 6)
def roE (e i : ℕ) : ℕ := ro₁ C (colE C e i)

/-! ### Masses -/
def pp (n w : ℕ) : ℕ := (gA (n +' 140) *' gB w) >>' 144
def mm (n w : ℕ) : ℕ := (gA (179 -' n) *' gB (512 -' w)) >>' 144
def cx (s P : ℕ) : ℕ := ((s *' P) +' 2199023255551999) /' 2199023255552000
def fx (s P : ℕ) : ℕ := (s *' P) /' 2199023255552000
def bad₂ (e w s g₁ g₂ : ℕ) : ℕ := (((gLo C e -' g₁) +' (g₂ -' gHi C e)) +' bad C e) +' ((w -' 512) +' (1 -' s))

/-! ### Upper bound of the offset from the force -/
/-- Bound of the prior mass of the box from the survival number `qx`. -/
def mBd (qx : ℕ) : ℕ := mn(C.Bm, ce₁ (qx *' 2097152000) C.Qd -' 2097152000)
def lo₄ (e w s g₁ g₂ o₂ Q V j S : ℕ) : ℕ := mn(o₂, (((((Nat.succ g₂) /' 2) +' S) +' ((((g₂ +' 2097152000) *' ((mBd C Q +' 2097152000) *' lsA C j)) /' 202824096036516704239472512860160000) +' (lsB C j +'
    ((s *' 1099511627776) +' C.t₂)))) -' ((s *' (((512 -' w) *' flE C e 0) +' (w *' flE C e 1))) /' 4294967296000)) +' (V *' o₂))
def lo₃ (e w s g₁ g₂ o₂ qx qr V j : ℕ) : ℕ := lo₄ C e w s g₁ g₂ o₂ qx V j
  ((((((qr *' 2097152000) +' Nat.pred C.Qb) /' C.Qb) *' C.P₂) +' 2097151999) /' 2097152000)
def lo₂ (e w s g₁ g₂ o₂ qx qa qr b j : ℕ) : ℕ := seqN (g₁ >>' 22) fun J => lo₃ C e w s g₁ g₂ o₂ qx qr
  (((((b +' 2097152000) *' C.Qa) -' (qa *' 2097152000)) +' ((j -' 2097152000) +' ((qr *' 2097152000) -' ((2097152000 -' j) *' C.Qb)))) +' bad₂ C e w s g₁ g₂) J
def lo₁ (e w s g₁ g₂ o₂ L₁ L₂ R₁ : ℕ) : ℕ := lo₂ C e w s g₁ g₂ o₂ (qhB ((C.cx -' L₂) >>' 20)) (qlB ((C.ca -' L₁) >>' 20)) (qhP ((C.cr +' R₁) >>' 20))
  (cx s (Nat.succ (pp (e &' 255) w))) (cx s (Nat.succ (mm (e &' 255) w)))
def loN (v g₁ g₂ o₂ L₁ L₂ R₁ : ℕ) : ℕ := seqN ((v >>' 3) &' 1048575) fun e => lo₁ C e ((v >>' 23) &' 1023) (v >>' 33) g₁ g₂ o₂ L₁ L₂ R₁

/-! ### Lower bound of the offset from the force -/
def hi₃ (e w s g₁ g₂ o₁ qy B V j : ℕ) : ℕ := mx(o₁, (((g₁ /' 2) +' ((((((qy *' 2097152000) /' C.Qc) *' C.P₁) /' 2097152000) +' (C.t₁ +' (s *' 1099511627776))))) -'
    ((((s *' (((512 -' w) *' roE C e 0) +' (w *' roE C e 1))) +' 4294967295999) /' 4294967296000) +'
      ((((g₂ +' 2097152000) *' (B *' hsA j)) /' 5070602400912917605986812821504000) +' hsB C j))) *' (1 -' V))
def hi₂ (e w s g₁ g₂ o₁ qx qy P M : ℕ) : ℕ := seqN (g₁ >>' 22) fun J => hi₃ C e w s g₁ g₂ o₁ qy (cx s (Nat.succ P) +' cx s (Nat.succ M))
  (((((qx *' 2097152000) -' ((fx s (Nat.pred P) +' 2097152000) *' C.Qd)) +' (((2097152000 -' fx s (Nat.pred M)) *' C.Qc) -' (qy *' 2097152000))) +'
    ((cx s (Nat.succ P) -' C.Bm) +' (cx s (Nat.succ M) -' 2097152000))) +' bad₂ C e w s g₁ g₂) J
def hi₁ (e w s g₁ g₂ o₁ L₂ R₂ : ℕ) : ℕ := hi₂ C e w s g₁ g₂ o₁ (qhB ((C.cx -' L₂) >>' 20)) (qlP ((C.cy +' R₂) >>' 20)) (pp (e &' 255) w) (mm (e &' 255) w)
def hiN (v g₁ g₂ o₁ L₂ R₂ : ℕ) : ℕ := seqN ((v >>' 3) &' 1048575) fun e => hi₁ C e ((v >>' 23) &' 1023) (v >>' 33) g₁ g₂ o₁ L₂ R₂

/-! ### Risks -/
/-- `a+2^52` for an entry `a > 0`, and 0 for no entry. -/
def enc (a : ℕ) : ℕ := a +' (4503599627370496 *' (1 -' (1 -' a)))
def dcH (x y : ℕ) : ℕ := x +' (281474976710656 *' ((1 -' x) +' y))
def rlE (K i : ℕ) : ℕ := RT.rec (motive := fun _ => ℕ) 0 (fun s m N => enc (((N >>' (40 *' (i -' s))) &' 1099511627775) *' (1 -' (i -' m))))
  (fun _ _ _ _ _ => 0) (Red.row C.L K)
def rhE (K i : ℕ) : ℕ := RT.rec (motive := fun _ => ℕ) 281474976710656 (fun s m N => dcH ((N >>' (40 *' (mn(i, m) -' s))) &' 1099511627775) (s -' i))
  (fun _ _ _ _ _ => 281474976710656) (Red.row C.H K)

/-! ### Credits of the two cells -/
/-- `KW*(x-y)/G`, a bound from below and one from above, as difference of two numbers. -/
def gmN (G : ℕ) : ℕ := G -' ((G /' 8388608) +' 1)
def gpN (G : ℕ) : ℕ := (G +' (G /' 8388608)) +' 1
def cdL (x : ℕ) : ℕ := (84 *' ((x *' x) /' 2097152000)) /' 100000
def cdH (v x : ℕ) : ℕ := (((168 *' (((x *' x) +' 2097151999) /' 2097152000)) +' v) +' 99999) /' 100000
/-- `X-KW*(A+e-B)/G` rounded down, `V` tests. -/
def dl₂ (X Y S B G V : ℕ) : ℕ := ((X +' ((52428800000 *' (B -' S)) /' gpN G)) -' (Y +' ce₁ (52428800000 *' (S -' B)) (gmN G))) *' (1 -' (V +' (1 -' gmN G)))
def dl₁ (X Y A B G V : ℕ) : ℕ := dl₂ X Y (A +' (((A +' B) /' 134217728) +' 1)) B G V
/-- `X+KW*(B+e-A)/G` rounded up. -/
def dh₂ (X Y S A G V : ℕ) : ℕ := ((X +' ce₁ (52428800000 *' (S -' A)) (gmN G)) -' (Y +' ((52428800000 *' (A -' S)) /' gpN G))) +' (1125899906842624 *' (V +' (1 -' gmN G)))
def dh₁ (X Y A B G V : ℕ) : ℕ := dh₂ X Y (B +' (((A +' B) /' 134217728) +' 1)) A G V
def wO (E : ℕ) : ℕ := E &' 5192296858534827628530496329220095
def jO (E : ℕ) : ℕ := E >>' 112
def crA₁ (j b E E' : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ)
  (dl₁ (5242880 *' C.i₁) 0 (wO E') C.w₁ (C.J₁ +' jO E') (b -' 18561)) (dl₁ (5242880 *' C.i₁) 0 (wO E) C.w₁ (C.J₁ -' jO E) (1 -' j)) (Nat.ble j C.i₁)
/-- Left cell of width at least `5242880*j`. -/
def crA (j : ℕ) : ℕ := cdL (crA₁ C j (j -' C.i₁) (entW (C.i₁ -' j)) (entW (j -' C.i₁)))
/-- Right cell of width at most `5242880*j`. -/
def crB₁ (j b E : ℕ) : ℕ := dh₁ 0 (5242880 *' C.i₁) (wO E) C.w₁ (jO E -' C.J₁) ((b -' 18561) +' (1 -' j))
def crB (j : ℕ) : ℕ := cdH C.vR (crB₁ C j (C.i₁ +' j) (entW (C.i₁ +' j)))
/-- Left cell of width at most `5242880*j`. -/
def crC₁ (j b E E' : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ)
  (dh₁ (5242880 *' C.i₂) 0 (wO E') C.w₂ (C.J₂ +' jO E') (b -' 18561)) (dh₁ (5242880 *' C.i₂) 0 (wO E) C.w₂ (C.J₂ -' jO E) (1 -' j)) (Nat.ble j C.i₂)
def crC (j : ℕ) : ℕ := cdH C.vL (crC₁ C j (j -' C.i₂) (entW (C.i₂ -' j)) (entW (j -' C.i₂)))
/-- Right cell of width at least `5242880*j`. -/
def crD₁ (j b E : ℕ) : ℕ := dl₁ 0 (5242880 *' C.i₂) (wO E) C.w₂ (jO E -' C.J₂) ((b -' 18561) +' (1 -' j))
def crD (j : ℕ) : ℕ := cdL (crD₁ C j (C.i₂ +' j) (entW (C.i₂ +' j)))

/-! ### Lower bound of the offset from the tie -/
def ta₃ (g₁ g₂ o₁ V p q : ℕ) : ℕ := mx(o₁, ((68719476736 +' (((p -' q) *' 26214400000) /' g₂)) -' ((((q -' p) *' 26214400000) +' Nat.pred g₁) /' g₁)) *' (1 -' V))
def ta₂ (w g₁ g₂ o₁ V a b c d j k : ℕ) : ℕ := ta₃ g₁ g₂ o₁ V
  ((((((512 -' w) *' a) +' (w *' b)) /' 512) -' 4503599627370496) +' (C.el +' crA C j))
  (mn(629145600, C.wh +' ((((w *' c) +' ((512 -' w) *' d)) +' 511) /' 512)) +' crB C k)
def ta₁ (n w g₁ g₂ o₁ L₁ R₂ qa qy P : ℕ) : ℕ := seqN (L₁ /' 5242880) fun j => seqN ((R₂ +' 5242879) /' 5242880) fun k => ta₂ C w g₁ g₂ o₁
  (((((P *' P) *' ((C.Qc -' qy) *' C.Qa)) -' (((qa -' C.Qa) *' C.Qc) *' 4835703278458516698824704000000))) +' ((n -' 178) +' (w -' 512)))
  (rlE C (n +' 140) ((g₂ +' 20971519) /' 20971520)) (rlE C (n +' 141) ((g₂ +' 20971519) /' 20971520))
  (rhE C (179 -' n) (g₁ /' 20971520)) (rhE C (180 -' n) (g₁ /' 20971520)) j k
def taN (v g₁ g₂ o₁ L₁ R₂ : ℕ) : ℕ := seqN ((v >>' 3) &' 255) fun n => ta₁ C n (v >>' 11) g₁ g₂ o₁ L₁ R₂
  (qlB ((C.ca -' L₁) >>' 20)) (qlP ((C.cy +' R₂) >>' 20)) (Nat.succ (pp n (v >>' 11)))

/-! ### Upper bound of the offset from the tie -/
def tb₃ (g₁ g₂ o₂ V p q : ℕ) : ℕ := mn(o₂, ((68719476736 +' ((((p -' q) *' 26214400000) +' Nat.pred g₁) /' g₁)) -' (((q -' p) *' 26214400000) /' g₂)) +' (V *' o₂))
def tb₂ (w g₁ g₂ o₂ V a b c d j k : ℕ) : ℕ := tb₃ g₁ g₂ o₂ V
  (mn(629145600, C.eh +' ((((512 -' w) *' a) +' (w *' b)) +' 511) /' 512) +' crC C j)
  ((C.wl +' ((((w *' c) +' ((512 -' w) *' d)) /' 512) -' 4503599627370496)) +' crD C k)
def tb₁ (n w g₁ g₂ o₂ L₂ R₁ qx qr P : ℕ) : ℕ := seqN ((L₂ +' 5242879) /' 5242880) fun j => seqN (R₁ /' 5242880) fun k => tb₂ C w g₁ g₂ o₂
  (((((qx -' C.Qd) *' C.Qb) *' 4835703278458516698824704000000) -' ((P *' P) *' ((C.Qb -' qr) *' C.Qd))) +' ((n -' 178) +' (w -' 512)))
  (rhE C (n +' 140) (g₁ /' 20971520)) (rhE C (n +' 141) (g₁ /' 20971520))
  (rlE C (179 -' n) ((g₂ +' 20971519) /' 20971520)) (rlE C (180 -' n) ((g₂ +' 20971519) /' 20971520)) j k
def tbN (v g₁ g₂ o₂ L₂ R₁ : ℕ) : ℕ := seqN ((v >>' 3) &' 255) fun n => tb₁ C n (v >>' 11) g₁ g₂ o₂ L₂ R₁
  (qhB ((C.cx -' L₂) >>' 20)) (qhP ((C.cr +' R₁) >>' 20)) (Nat.pred (pp n (v >>' 11)))

/-! ### The laws between the coordinates -/
abbrev St := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
def td₃ (k : St) (g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ) : Bool := k g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂
  (mx(L₁, d₁ +' C.l₁)) (mn(L₂, d₂ +' C.l₂)) (mx(R₁, e₁ +' C.r₁)) (mn(R₂, e₂ +' C.r₂))
def td₂ (k : St) (g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ) : Bool := td₃ C k g₁ g₂ o₁ o₂
  (mx(d₁, ((g₁ /' 2) +' o₁) -' 68719476736)) (mn(d₂, (((Nat.succ g₂) /' 2) +' o₂) -' 68719476736))
  (mx(e₁, ((g₁ /' 2) +' 68719476736) -' o₂)) (mn(e₂, (((Nat.succ g₂) /' 2) +' 68719476736) -' o₁)) L₁ L₂ R₁ R₂
def td (k : St) (g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ) : Bool := td₂ C k (mx(g₁, d₁ +' e₁)) (mn(g₂, d₂ +' e₂))
  (mx(mx(o₁, (d₁ +' 68719476736) -' ((Nat.succ g₂) /' 2)), ((g₁ /' 2) +' 68719476736) -' e₂))
  (mn(mn(o₂, (d₂ +' 68719476736) -' (g₁ /' 2)), (((Nat.succ g₂) /' 2) +' 68719476736) -' e₁)) d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂

/-! ### The plan -/
def isN (n : ℕ) : Bool := Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) n
/-- Empty, or inside the target. -/
def endN (g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ) : Bool := Bool.rec (motive := fun _ => Bool)
  (Nat.ble 1 ((((g₁ -' g₂) +' (o₁ -' o₂)) +' ((d₁ -' d₂) +' (e₁ -' e₂))) +' ((L₁ -' L₂) +' (R₁ -' R₂)))) true
  (Nat.beq ((((((W.g₁ -' g₁) +' (g₂ -' W.g₂)) +' ((W.o₁ -' o₁) +' (o₂ -' W.o₂))) +' ((W.d₁ -' d₁) +' (d₂ -' W.d₂))) +' ((W.e₁ -' e₁) +' (e₂ -' W.e₂))) +'
    (((W.L₁ -' L₁) +' (L₂ -' W.L₂)) +' ((W.R₁ -' R₁) +' (R₂ -' W.R₂)))) 0)
def two (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
def cutL (k : St) (g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ) : Bool := Bool.rec (motive := fun _ => Bool) true
  (td C k g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) (Nat.ble o₁ o₂)
def nG (k k' : St) (s g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ) : Bool :=
  two (td C k g₁ s o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) (td C k' (mx(g₁, s)) g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂)
def nO (k k' : St) (s g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ) : Bool :=
  two (td C k g₁ g₂ o₁ s d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) (td C k' g₁ g₂ s o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂)
/-- One word `v`; `ih` is the rest of the plan, `i` the next word. -/
def nd (ih : ℕ → St) (i v g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) (endN W g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) (fun y _ =>
  Nat.rec (motive := fun _ => Bool) (nG C (ih i) (ih ((v >>' 3) &' 65535)) (v >>' 19) g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) (fun y _ =>
  Nat.rec (motive := fun _ => Bool) (nO C (ih i) (ih ((v >>' 3) &' 65535)) (v >>' 19) g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) (fun y _ =>
  Nat.rec (motive := fun _ => Bool) (cutL C (ih i) g₁ g₂ o₁ (loN C v g₁ g₂ o₂ L₁ L₂ R₁) d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) (fun y _ =>
  Nat.rec (motive := fun _ => Bool) (cutL C (ih i) g₁ g₂ (hiN C v g₁ g₂ o₁ L₂ R₂) o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) (fun y _ =>
  Nat.rec (motive := fun _ => Bool) (cutL C (ih i) g₁ g₂ (taN C v g₁ g₂ o₁ L₁ R₂) o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) (fun _ _ =>
    cutL C (ih i) g₁ g₂ o₁ (tbN C v g₁ g₂ o₂ L₂ R₁) d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) y) y) y) y) y) (v &' 7)
def runN (n : ℕ) : ℕ → St := Nat.rec (motive := fun _ => ℕ → St) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => false)
  (fun _ ih i g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ =>
    seqN ((C.P >>' (80 *' i)) &' 1208925819614629174706175) fun v => nd C W ih (Nat.succ i) v g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂) n

/-! ### From the certificate -/
open Red (nt zs mx)
def j1N (z : ℤ) : ℕ := Bool.rec (motive := fun _ => ℕ) 8808038400 9646899200 (Col.zle 32505856000 z)
def j2N (z : ℤ) : ℕ := Bool.rec (motive := fun _ => ℕ) 2097152000 1279262720 (Col.zle 13526630400 z)
/-- The numbers of an interval `x` with the tables `T H L` and the plan `P`. -/
def mkN (T : BT) (H L : ℕ → RT) (P : ℕ) (x : Env) : FN where
  T := T
  H := H x.cls
  L := L x.cls
  P := P
  ca := nt x.k.c.lo +' 137440002047
  cr := nt x.k.c.lo
  cx := nt x.k.c.hi +' 137438953472
  cy := nt x.k.c.hi +' 1048575
  l₁ := nt x.k.l.lo
  l₂ := nt x.k.l.hi
  r₁ := nt x.k.r.lo
  r₂ := nt x.k.r.hi
  a₁ := nt x.k.va.lo
  a₂ := nt x.k.va.hi
  b₁ := nt x.k.vb.lo
  b₂ := nt x.k.vb.hi
  Qa := qhP (nt x.k.c.lo >>' 20)
  Qb := qlP ((nt x.k.c.lo +' 1048575) >>' 20)
  Qc := qhP (nt x.k.c.hi >>' 20)
  Qd := qlP ((nt x.k.c.hi +' 1048575) >>' 20)
  P₁ := nt x.k.piece.lo
  P₂ := nt x.k.piece.hi
  t₁ := nt (zs 68719476736 x.k.tau.hi)
  t₂ := nt (zs 68719476736 x.k.tau.lo)
  Bm := nt x.k.Bm
  sl := nt (zs (mx 8808038400 (zs x.k.gl 1048576000)) 1048576000)
  sr := nt (zs (mx 8808038400 (zs x.k.gr 1048576000)) 1048576000)
  E := nt x.k.E
  q₁ := nt x.k.q₁
  q₂ := nt x.k.q₂
  q₃ := nt x.k.q₃
  j₁ := j1N x.k.c.lo
  j₂ := j2N x.k.c.lo
  el := nt x.east.lo
  eh := nt x.east.hi +' 247464
  wl := nt x.west.lo
  wh := nt x.west.hi +' 247464
  vL := 84 *' nt x.VL
  vR := 84 *' nt x.VR
  i₁ := nt x.k.c.lo /' 5242880
  w₁ := wO (entW (nt x.k.c.lo /' 5242880))
  J₁ := jO (entW (nt x.k.c.lo /' 5242880))
  i₂ := (nt x.k.c.hi +' 5242879) /' 5242880
  w₂ := wO (entW ((nt x.k.c.hi +' 5242879) /' 5242880))
  J₂ := jO (entW ((nt x.k.c.hi +' 5242879) /' 5242880))
  m₁ := nt x.k.L₀
  m₂ := nt x.k.U₀
  m₃ := nt x.k.R₀
  m₄ := nt x.k.S₀
/-- The first box, after the laws: it must lie in the widths of the interval. -/
def rt (n g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ) : Bool := Bool.rec (motive := fun _ => Bool) false
  (runN C W n 0 g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂)
  (Nat.beq (((C.m₁ -' L₁) +' (L₂ -' C.m₂)) +' (((C.m₃ -' R₁) +' (R₂ -' C.m₄)) +' (8808038400 -' g₁))) 0)
def root (n g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂ : ℕ) : Bool := td C (rt C W n) g₁ g₂ o₁ o₂ d₁ d₂ e₁ e₂ L₁ L₂ R₁ R₂
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Fast
