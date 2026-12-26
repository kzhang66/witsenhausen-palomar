/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EB_M

@[expose] public section

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option maxRecDepth 20000
set_option exponentiation.threshold 20000
/-! Endpoint matrix, part 4: the program evaluated at one node of the grid. All numbers are in units 2^-40. -/
namespace Wits.Gaussian.V14.Red.EP
/-- polynomial with natural coefficients, lowest first -/
def hr (L : List Nat) (m : Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add a (Nat.mul m ih)) L
def packL (X : Nat) (L : List Nat) : Nat := hr L X
/-- constants of one cell in one orientation; polynomial coefficients in units 2^-130 -/
structure CD where
  neg : Bool
  sg : Nat
  pp : List Nat
  pn : List Nat
  ap : List Nat
  an : List Nat
  bp : List Nat
  bn : List Nat
  lp : List Nat
  ln : List Nat
  rp : List Nat
  rn : List Nat
  elp : Nat
  eln : Nat
  erp : Nat
  ern : Nat
def poly (p n : List Nat) (m : Nat) : B3 := ⟨Nat.shiftRight (hr p m) 90,Nat.shiftRight (hr n m) 90,3⟩
def dN : Nat := 151182848820
def d2N : Nat := 20787641713
def etN (sg m : Nat) : Nat :=
  Nat.add (Nat.add (Nat.div (Nat.mul (Nat.mul sg 102) (Nat.add (Nat.mul 16 m) 275)) 200000)
    (Nat.div (Nat.mul (Nat.pow m 7) 21426371106959261696) 6700000000000000000000000000000)) 6597074
def epN (et : Nat) : Nat := Nat.add (Nat.add 5178699769 et) (Nat.div et 200)
/-- v*e/(1-ep), rounded up -/
def rel (v e ep : Nat) : Nat := Nat.add (Nat.div (Nat.mul v e) (Nat.sub S ep)) 1
def mag (b : B3) : Nat := Nat.add (Nat.add b.p b.n) b.r
/-- the values of one cell at one node -/
structure CV where
  q : B3
  A : B3
  B : B3
  gl : B3
  gr : B3
  l : Nat
  r : Nat
  et : Nat
  ep : Nat
def cellK4 (d : CD) (q A B gl : B3) (l et ep m : Nat) (k : CV → Nat) : Nat :=
  fz (poly d.rp d.rn m) fun r => fz (div3 r q) fun h => fz (wid h (rel (mag h) (Nat.add et ep) ep)) fun gr => bnd (Nat.add r.p 3) fun rk => k ⟨q,A,B,gl,gr,l,rk,et,ep⟩
def cellK3 (d : CD) (q A B : B3) (et ep m : Nat) (k : CV → Nat) : Nat :=
  fz (poly d.lp d.ln m) fun l => fz (div3 l q) fun g => fz (wid g (rel (mag g) (Nat.add et ep) ep)) fun gl => bnd (Nat.add l.p 3) fun lk => cellK4 d q A B gl lk et ep m k
def cellK2 (d : CD) (q A : B3) (et ep m : Nat) (k : CV → Nat) : Nat :=
  fz (div3 (poly d.bp d.bn m) q) fun b => fz (wid b (Nat.add (Nat.add (Nat.div (Nat.mul 11 d.sg) 40) 1) (rel d2N ep ep))) fun B => cellK3 d q A B et ep m k
def cellK1 (d : CD) (q : B3) (et ep m : Nat) (k : CV → Nat) : Nat :=
  fz (div3 (poly d.ap d.an m) q) fun a => fz (wid a (Nat.add d.sg (rel (Nat.add dN (mag a)) ep ep))) fun A => cellK2 d q A et ep m k
def cellK (d : CD) (m : Nat) (k : CV → Nat) : Nat :=
  bnd (etN d.sg m) fun et => bnd (epN et) fun ep => fz (poly d.pp d.pn m) fun q => cellK1 d q et ep m k
def sgB (neg : Bool) (v : Nat) : B3 := Bool.rec (motive := fun _ => B3) ⟨v,0,1⟩ ⟨0,v,1⟩ neg
/-- bulk derivative over the share -/
def jB (nu x : B3) (v : CV) (k : B3 → B3 → Nat) : Nat :=
  fz (add3 one3 (mul3 nu x)) fun t => fz (add3 t (add3 (mul3 v.A (add3 x (neg3 nu))) (neg3 v.B))) fun j => k t j
/-- both test radii for the bulk rows -/
def kfN (t nu : B3) (xq : Nat) : Nat :=
  Nat.add (Nat.add (mag t) (Nat.add (shr (Nat.mul nu.r xq)) 1)) (Nat.add (shr (Nat.mul dN (Nat.add (Nat.add xq (Nat.add nu.p nu.n)) dN))) 1)
def beN (nu : B3) (sg xq : Nat) : Nat :=
  Nat.add (shr (Nat.mul (Nat.add nu.r sg) (Nat.add xq dN))) (Nat.add (shr (Nat.mul (Nat.add (Nat.add nu.p nu.n) dN) sg)) 2)
def kbN (kap kf : Nat) : Nat := Nat.add (shr (Nat.mul kap kf)) 1
def rkN (kap kf be et : Nat) : Nat := Nat.add (shr (Nat.mul kap (Nat.add (Nat.add (shr (Nat.mul et (Nat.add kf be))) 1) be))) 1
def KL : List Nat := [1361129467683753853853498429727072845824, 1497242414452129239238848272699780131, 823483327948671081581366549984880, 301943886914512729913167734995, 83034568901491000726121128, 18267605158328020159747, 3349060945693470363]
/-- six centres and radii -/
structure FV where
  a0 : B3
  a1 : B3
  a2 : B3
  a3 : B3
  a4 : B3
  a5 : B3
def cen (F : FV) : List Nat := [F.a0.p,F.a0.n,F.a1.p,F.a1.n,F.a2.p,F.a2.n,F.a3.p,F.a3.n,F.a4.p,F.a4.n,F.a5.p,F.a5.n]
def rad (F : FV) : List Nat := [F.a0.r,F.a1.r,F.a2.r,F.a3.r,F.a4.r,F.a5.r]
def mags (F : FV) : List Nat := [mag F.a0,mag F.a1,mag F.a2,mag F.a3,mag F.a4,mag F.a5]
def X : Nat := 1766847064778384329583297500742918515827483896875618958121606201292619776
def Y : Nat := 94971145180789141405469863695884969990692470634685116742800956330585166286696033875105787408321105016172948848387979899381078776548058719274153038481919330076987462588432197778346974895637755344856609332899271782077461008182119361693275785914457910967149403472811089067095457018656127063791202559391107981952290497413671516189054715030212151457729925746607341068107450556036691253445520158175442766273106804460580598760425795931407058821363012979657287013264796313022267140908229491284859997425339970007394059640858536497878915778164024704513828250590897948604589281308443672576
def geo (a : Nat) : Nat := Nat.add 1 (Nat.mul a (Nat.add 1 (Nat.mul a (Nat.add 1 (Nat.mul a (Nat.add 1 (Nat.mul a (Nat.add 1 (Nat.mul a (Nat.add 1 (Nat.mul a (Nat.add 1 (Nat.mul a 1)))))))))))))
/-- one row of six radii -/
def rowN (kb rk ke R M : Nat) : Nat := Nat.add (Nat.add (Nat.mul kb R) (Nat.mul rk M)) (Nat.mul (Nat.mul 64 ke) (packL X [1,1,1,1,1,1]))
/-- everything that one cell contributes as a test cell: 24 groups of 8 digits, then 18 radii and 6 slope digits; the third number bounds all sizes -/
def test4 (v : CV) (F V : FV) (m ph kap kf be : Nat) (dl dr sl sr : B3) (R M el er : Nat) (k : Nat → Nat → Nat → Nat) : Nat :=
  k (Nat.mul (Nat.add (packL Y (cen F)) (Nat.mul (Nat.pow Y 12) (packL Y (cen V)))) (Nat.mul ph (geo (Nat.mul m X))))
    (Nat.add (Nat.mul ph (rowN (kbN kap kf) (rkN kap kf be v.et) kap R M))
     (Nat.add (Nat.mul (Nat.pow X 6) (Nat.mul ph (rowN (kbN v.l (Nat.add dl.p dl.n)) (rkN v.l (Nat.add dl.p dl.n) dl.r v.et) v.l R M)))
     (Nat.add (Nat.mul (Nat.pow X 12) (Nat.mul ph (rowN (kbN v.r (Nat.add dr.p dr.n)) (rkN v.r (Nat.add dr.p dr.n) dr.r v.et) v.r R M)))
      (Nat.mul (Nat.pow X 18) (packL X [Nat.mul el sl.p,Nat.mul el sl.n,Nat.mul el (Nat.add (Nat.add (shr (Nat.mul v.et (mag sl))) 1) sl.r),
        Nat.mul er sr.p,Nat.mul er sr.n,Nat.mul er (Nat.add (Nat.add (shr (Nat.mul v.et (mag sr))) 1) sr.r)])))))
    (Nat.add (packL 1 (cen V)) (Nat.add (Nat.add (mag sl) (mag sr)) (Nat.add (Nat.add kap (Nat.add kf be)) (Nat.add (Nat.add (mag dl) (mag dr)) (Nat.add v.l v.r)))))
def test3 (v : CV) (F V : FV) (m ph kap kf be : Nat) (dl dr sl sr : B3) (k : Nat → Nat → Nat → Nat) : Nat :=
  bnd (packL X (rad F)) fun R => bnd (packL X (mags F)) fun M => bnd (Nat.mul ph v.l) fun el => bnd (Nat.mul ph v.r) fun er =>
  test4 v F V m ph kap kf be dl dr sl sr R M el er k
def slB (dl x e : B3) : B3 := mul3 dl (add3 one3 (frac (mul3 dl (add3 x (neg3 e))) 1 2))
def test2 (d : CD) (v : CV) (nu x t : B3) (F V : FV) (m xq ph : Nat) (k : Nat → Nat → Nat → Nat) : Nat :=
  bnd (Nat.add (Nat.shiftRight (hr KL m) 90) 4) fun kap => bnd (kfN t nu xq) fun kf => bnd (beN nu d.sg xq) fun be =>
  fz (add3 nu ⟨d.elp,d.eln,Nat.add d.sg 1⟩) fun dl => fz (add3 nu ⟨d.erp,d.ern,Nat.add d.sg 1⟩) fun dr =>
  fz (slB dl x ⟨d.elp,d.eln,Nat.add d.sg 1⟩) fun sl => fz (slB dr x ⟨d.erp,d.ern,Nat.add d.sg 1⟩) fun sr => test3 v F V m ph kap kf be dl dr sl sr k
def test1 (nu : B3) (F : FV) (v0 v1 v2 : B3) (k : FV → Nat) : Nat :=
  fz (mul3 nu F.a3) fun v3 => fz (mul3 nu F.a4) fun v4 => fz (mul3 nu F.a5) fun v5 => k ⟨v0,v1,v2,v3,v4,v5⟩
def testV (nu : B3) (F : FV) (k : FV → Nat) : Nat :=
  fz (mul3 nu F.a0) fun v0 => fz (mul3 nu F.a1) fun v1 => fz (mul3 nu F.a2) fun v2 => test1 nu F v0 v1 v2 k
def testK (d : CD) (v : CV) (nu x t : B3) (m xq ph : Nat) (F : FV) (k : Nat → Nat → Nat → Nat) : Nat :=
  testV nu F fun V => test2 d v nu x t F V m xq ph k
/-- table of exp(-(m/125)^2/2), 101 bits per entry -/
def phT (T m : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 101 m)) 2535301200456458802993406410751
/-- constants of a block -/
structure WD where
  l : CD
  r : CD
  MR : Nat
  G : B3
  eF : Nat
  FM : List Nat
def excess (L M : List Nat) : Nat := List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0) (fun a _ ih M => Nat.add (Nat.sub a (List.headD M 0)) (ih (List.tailD M []))) L M
def okq (q : B3) : Nat := Nat.add q.n (Nat.sub 4 q.p)
/-- the three functionals of a cell -/
def fun3 (d : CD) (s nu j : B3) (v : CV) (k : B3 → B3 → B3 → Nat) : Nat :=
  fz (mul3 s j) fun a0 => fz (add3 nu ⟨d.elp,d.eln,d.sg⟩) fun el => fz (add3 nu ⟨d.erp,d.ern,d.sg⟩) fun er =>
  fz (mul3 s (mul3 v.gl el)) fun a1 => fz (mul3 s (mul3 v.gr er)) fun a2 => k a0 a1 a2
/-- all conditions on one node: sizes, denominators, suprema -/
def szB (z : Nat) (F : FV) : Nat := Nat.shiftRight (Nat.add z (Nat.add (packL 1 (cen F)) (packL 1 (mags F)))) 52
def okc (v : CV) : Nat := Nat.add (okq v.q) (Nat.sub (Nat.add v.ep 1) S)
def nd6 (w : WD) (vl vr : CV) (u : B3) (F : FV) (phl b1 r1 z1 b2 r2 z2 : Nat) : Nat :=
  Nat.add b1 (Nat.add (Nat.mul (Nat.pow Y 24) b2) (Nat.mul (Nat.pow Y 48) (Nat.add r1 (Nat.add (Nat.mul (Nat.pow X 24) r2) (Nat.mul (Nat.pow X 48)
    (Nat.add (Nat.add (szB (Nat.add z1 z2) F) (Nat.add u.n (Nat.sub (Nat.add u.r 1) (Nat.add S u.p))))
      (Nat.add (excess (mags F) w.FM) (Nat.add (Nat.add (okc vl) (okc vr)) (Nat.sub 1 phl)))))))))
def nd5 (w : WD) (vl vr : CV) (u nl nr xl xr tl tr : B3) (m mr phl phr ql qr : Nat) (F : FV) : Nat :=
  testK w.l vl nl xl tl m ql phl F fun b1 r1 z1 => testK w.r vr nr xr tr mr qr phr F fun b2 r2 z2 => nd6 w vl vr u F phl b1 r1 z1 b2 r2 z2
def nd4 (w : WD) (vl vr : CV) (u sl sr nl nr xl xr : B3) (m mr phl phr ql qr : Nat) : Nat :=
  jB nl xl vl fun tl jl => jB nr xr vr fun tr jr =>
  fun3 w.l sl nl jl vl fun a0 a1 a2 => fun3 w.r sr nr jr vr fun a3 a4 a5 => nd5 w vl vr u nl nr xl xr tl tr m mr phl phr ql qr ⟨a0,a1,a2,a3,a4,a5⟩
def nd3 (w : WD) (vl vr : CV) (u sl sr : B3) (m mr phl phr : Nat) : Nat :=
  fz (wid (neg3 (add3 (mul3 sl vl.A) (mul3 sr (add3 w.G vr.A)))) (Nat.add (Nat.mul 128 w.eF) 1)) fun nl => fz (add3 nl w.G) fun nr =>
  bnd (Nat.div (Nat.mul m S) 125) fun ql => bnd (Nat.div (Nat.mul mr S) 125) fun qr =>
  nd4 w vl vr u sl sr nl nr (sgB w.l.neg ql) (sgB w.r.neg qr) m mr phl phr (Nat.add ql 1) (Nat.add qr 1)
def nd2 (w : WD) (vl vr : CV) (m mr phl phr : Nat) : Nat :=
  bnd (Nat.div (Nat.mul phr w.MR) phl) fun lm => fz (div3 (mul3 ⟨lm,0,Nat.add (Nat.shiftRight lm 16) 3⟩ vr.q) vl.q) fun u0 =>
  fz (wid u0 (rel (mag u0) (Nat.add vl.ep vr.ep) vl.ep)) fun u =>
  fz (div3 one3 ⟨Nat.add S u.p,0,u.r⟩) fun s0 => fz (wid s0 w.eF) fun sl => fz (wid (add3 one3 (neg3 s0)) w.eF) fun sr => nd3 w vl vr u sl sr m mr phl phr
/-- the packed contribution of one node -/
def nd (T : Nat) (w : WD) (m mr : Nat) : Nat :=
  bnd (phT T m) fun phl => bnd (phT T mr) fun phr => cellK w.l m fun vl => cellK w.r mr fun vr => nd2 w vl vr m mr phl phr
def z3 : B3 := ⟨0,0,0⟩
def ne6 (w : WD) (vl : CV) (F : FV) (phl b1 r1 z1 : Nat) : Nat :=
  Nat.add b1 (Nat.mul (Nat.pow Y 48) (Nat.add r1 (Nat.mul (Nat.pow X 48) (Nat.add (szB z1 F) (Nat.add (excess (mags F) w.FM) (Nat.add (okc vl) (Nat.sub 1 phl)))))))
def ne4 (w : WD) (vl : CV) (sl nl xl : B3) (m phl ql : Nat) : Nat :=
  jB nl xl vl fun tl jl => fun3 w.l sl nl jl vl fun a0 a1 a2 => testK w.l vl nl xl tl m ql phl ⟨a0,a1,a2,z3,z3,z3⟩ fun b1 r1 z1 => ne6 w vl ⟨a0,a1,a2,z3,z3,z3⟩ phl b1 r1 z1
def ne2 (w : WD) (vl : CV) (m phl : Nat) : Nat :=
  fz (wid one3 w.eF) fun sl => fz (wid (neg3 (mul3 sl vl.A)) (Nat.add (Nat.mul 128 w.eF) 1)) fun nl =>
  bnd (Nat.div (Nat.mul m S) 125) fun ql => ne4 w vl sl nl (sgB w.l.neg ql) m phl (Nat.add ql 1)
/-- the packed contribution of one node beyond the outermost cell -/
def nd1 (T : Nat) (w : WD) (m : Nat) : Nat := bnd (phT T m) fun phl => cellK w.l m fun vl => ne2 w vl m phl
/-- sum over the nodes i < n of a block -/
def runN (f : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i v => Nat.add v (f i)) n
end Wits.Gaussian.V14.Red.EP
