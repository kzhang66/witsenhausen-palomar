/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.W19Exp

@[expose] public section

/-! The evaluator for one observation row. Only definitions; every value is a `Q` at scale `2^56`
(accumulators at scale `2^112`). Cell lists of a segment are given; cells left out are tested. -/
namespace W19
set_option autoImplicit false

def ONE : ℕ := 2^56
def zeroQ : Q := ⟨0,0,0,0,0,0⟩

def forceD {α : Sort*} : List (ℕ × Q) → (List (ℕ × Q) → α) → α
  | [],k => k []
  | P::l,k => seqN P.1 fun i => P.2.force fun q => forceD l fun l => k ((i,q)::l)
theorem forceD_eq {α : Sort*} (l : List (ℕ × Q)) (k : List (ℕ × Q) → α) : forceD l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons P l ih => rw [forceD,seqN_eq,Q.force_eq,ih]

structure Cell where
  U : Q
  tau : Q
  mu : List Q
  b : ℕ
  bz : ℕ
  w0 : ℕ
  lx : ℤ
structure Knot where
  L : Q
  u : Q
  lx : ℤ
/-- Data of one panel. `diff i k c` holds the lift difference of cells `k` and `i` at scale `2^60`. -/
structure Panel where
  S : Shape
  H : ℕ
  MS : ℕ
  MT : ℕ
  U : ℕ
  cells : List Cell
  hi : List Knot
  lo : List Knot
  base : Q
  steps : List (ℤ × Q)
  diff : List (List (List ℤ))
  cuts : List ℕ
/-- Rows `j0 .. j0+n-1`. `near` lists the source cells, `site` the observed cells,
`src` the kept jump terms (column, side), `obs` the observed cut ends. -/
structure Seg where
  j0 : ℤ
  n : ℕ
  win : ℕ
  near : List ℕ
  site : List ℕ
  src : List (ℕ × Bool)
  obs : List (ℕ × Bool)

variable (S : Shape)
def half (P : Q) : Q := S.scale 1 1 P
def quarter (P : Q) : Q := S.scale 1 2 P
def unitQ : Q := ⟨ONE,0,0,0,0,0⟩
def getQ (l : List Q) (i : ℕ) : Q := l.getD i zeroQ

/-- Position and Jacobian of the shifted observation. -/
def shiftRow (P : Panel) (j : ℤ) : Q × Q :=
  let x := j*ONE/P.H
  let r := P.steps.foldl (fun (A : Q × Q) (s : ℤ × Q) =>
    let g := sig (2*x-s.1)
    let m := s.2.mag
    let d := (2*g.1*(ONE-g.1)) >>> 56
    ((A.1.add (s.2.times g.1)).pad (g.2*m),(A.2.add (s.2.times d)).pad ((2*g.2+2)*m)))
    ((P.base.times ONE),(⟨ONE*ONE,0,0,0,0,0⟩ : Q))
  ((P.S.down 56 r.1).add ⟨x,0,0,0,0,1⟩,P.S.down 56 r.2)

/-- `r^l/l!` for `r = r0/2^10` at scale `2^56`. -/
def coefP (r0 : ℤ) (l : ℕ) : ℤ := r0^l*(ONE:ℤ)/((l.factorial*2^(10*l) : ℕ):ℤ)

/-- `∑ r^l/l! * m_l` at scale `2^112`. -/
def dotP (r0 : ℤ) : ℕ → List Q → Q
  | _,[] => zeroQ
  | l,P::m => ((P.times (coefP r0 l)).pad P.mag).add (dotP r0 (l+1) m)

/-- Upper bound of `exp (a/2^56)` at scale `2^60`. -/
def expU (a : ℕ) : ℕ := bif Nat.ble a (2^62) then (expI a).hi else 2^(2*(a/ONE+1)+60)

def tailN (n y E : ℕ) : ℕ := y^n*E/(n.factorial*2^(56*n))+1

/-- The moments `P 0, P 1, P 2` of a cell at `R`. -/
def moments (MS : ℕ) (C : Cell) (R : Q) : Q × Q × Q :=
  let r0 := (R.a+2^47) >>> 48
  let e := quarter S ⟨R.a-r0*2^48,R.b,R.c,R.w,R.z,R.r⟩
  let s0 := S.down 56 (dotP r0 0 (C.mu.take (MS+1)))
  let s1 := S.down 56 (dotP r0 0 ((C.mu.drop 1).take (MS+1)))
  let s2 := S.down 56 (dotP r0 0 ((C.mu.drop 2).take (MS+1)))
  let s3 := S.down 56 (dotP r0 0 ((C.mu.drop 3).take (MS+1)))
  let s4 := S.down 56 (dotP r0 0 ((C.mu.drop 4).take (MS+1)))
  let rb := r0.natAbs*C.b/2^8+1
  let q := 4*e.mag*C.b/ONE+1
  let E := expU rb*expU q/2^64+1
  let t := (2*tailN (MS+1) rb E+tailN 3 q E)*C.w0/ONE+1
  let t1 := t*C.b/ONE+1
  let t2 := t1*C.b/ONE+1
  let f := fun x y z => x.add (S.mul e (y.add (half S (S.mul e z))))
  ((f s0 s1 s2).pad t,(S.scale 1 2 (f s1 s2 s3)).pad t1,(S.scale 1 4 (f s2 s3 s4)).pad t2)

/-- Lower bound of the distance of two values, less `b`. -/
def gapN (Y U : Q) (b : ℕ) : ℕ := (Y.a-U.a).natAbs-(Y.dev+U.dev+b)
/-- Upper bound of twice the logarithm of `2^56*n`, at scale `2^56`. -/
def ladder (n : ℕ) : List ℕ → ℕ
  | [] => n
  | k::l => bif Nat.ble n (2^k) then k else ladder n l
/-- `n ≤ 2^(bitsN n)`; the kernel has no fast `Nat.log2`. -/
def bitsN (n : ℕ) : ℕ := ladder n [18,19,20,21,22,23,24,25,26,27,28,30,32,36,40,64]
def lnTwo (n : ℕ) : ℕ := (bitsN n+56)*99900000000000000

def fifthQ : ℤ := 922337203685477581  -- 0.2 * 2^62
def unitN : ℤ := 1839796536686825613   -- normal constant * 2^62

structure RowOut where
  site : List (List Q)        -- for every observed cell: the series coefficients
  speed : List (List Q)       -- for every observed cell: the column speeds
  rem : List ℕ
  ends : List (Q × List Q × Q)
  ok : Bool

/-- Speeds of all columns seen from cell `i`. -/
def speeds (P : Panel) (d : List (ℕ × Q)) (jump : List (ℕ × Q)) (i : ℕ) : List Q :=
  (List.range P.U).map fun c =>
    let o := jump.foldl (fun (A : Q) (e : ℕ × Q) => bif Nat.beq e.1 c then A.add (e.2.times (2^60)) else A) zeroQ
    let o := d.foldl (fun (A : Q) (e : ℕ × Q) =>
      (A.add (e.2.times (((P.diff.getD i []).getD e.1 []).getD c 0))).pad e.2.mag) o
    (P.S.down 60 o).pad 16

/-- `G R^m/m!` and the site coefficients. -/
def series (R p0 p1 : Q) : ℕ → ℕ → Q → Q → Q → List Q
  | 0,_,_,_,_ => []
  | n+1,m,w2,w1,w =>
    let L := S.tidy (((S.mul w p0).add (S.mul w1 p1)).sub (S.scale 1 4 w2))
    L.force fun L => (S.near (2^62/(m+1)) 62 (S.mul w R)).force fun w' =>
      L :: series R p0 p1 n (m+1) w1 w w'

/-- Bound of the omitted part of the site series, without the column speed. -/
def siteTail (MT b : ℕ) (R p0 p1 G : Q) : ℕ :=
  let rb := R.mag*b/ONE+1
  let E := expU rb/16+1
  let t := tailN (MT+1) rb E*p0.mag/ONE + tailN MT rb E*(p1.mag*b/ONE+1)/ONE +
    tailN (MT-1) rb E*(b*b/ONE+1)/ONE + 3
  t*G.mag/ONE+1

def momentsF (MS : ℕ) (C : Cell) (R : Q) : Q × Q × Q :=
  seqZ ((R.a+2^47) >>> 48) fun r0 =>
  (quarter S ⟨R.a-r0*2^48,R.b,R.c,R.w,R.z,R.r⟩).force fun e =>
  (S.down 56 (dotP r0 0 (C.mu.take (MS+1)))).force fun s0 =>
  (S.down 56 (dotP r0 0 ((C.mu.drop 1).take (MS+1)))).force fun s1 =>
  (S.down 56 (dotP r0 0 ((C.mu.drop 2).take (MS+1)))).force fun s2 =>
  (S.down 56 (dotP r0 0 ((C.mu.drop 3).take (MS+1)))).force fun s3 =>
  (S.down 56 (dotP r0 0 ((C.mu.drop 4).take (MS+1)))).force fun s4 =>
  seqN (r0.natAbs*C.b/2^8+1) fun rb => seqN (4*e.mag*C.b/ONE+1) fun q =>
  seqN (expU rb*expU q/2^64+1) fun E =>
  seqN ((2*tailN (MS+1) rb E+tailN 3 q E)*C.w0/ONE+1) fun t =>
  seqN (t*C.b/ONE+1) fun t1 => seqN (t1*C.b/ONE+1) fun t2 =>
  let f := fun x y z => x.add (S.mul e (y.add (half S (S.mul e z))))
  ((f s0 s1 s2).pad t,(S.scale 1 2 (f s1 s2 s3)).pad t1,(S.scale 1 4 (f s2 s3 s4)).pad t2)
theorem momentsF_eq (MS : ℕ) (C : Cell) (R : Q) : momentsF S MS C R = moments S MS C R := by
  unfold momentsF moments
  simp only [seqZ_eq,seqN_eq,Q.force_eq]

structure Src where
  i : ℕ
  R : Q
  G : Q
  p0 : Q
  p1 : Q
  p2 : Q

def cellAt (P : Panel) (i : ℕ) : Cell := P.cells.getD i ⟨zeroQ,zeroQ,[],0,0,0,0⟩
/-- Right end of cell `f` (`false`) or left end of cell `f+1` (`true`). -/
def endAt (f : ℕ) (e : Bool) : ℕ := bif e then f+1 else f
def knotAt (P : Panel) (f : ℕ) (e : Bool) : Knot :=
  bif e then P.lo.getD (f+1) ⟨zeroQ,zeroQ,0⟩ else P.hi.getD f ⟨zeroQ,zeroQ,0⟩
def cutAt (P : Panel) (c : ℕ) : ℕ := P.cuts.getD c 0
/-- Offset of the observation from a point. -/
def centred (Y U : Q) : Q := S.tidy (Y.sub U)
/-- Any linear function near the logarithm of the winning term. -/
def tiltT (Rw tau p0 : Q) : Q :=
  S.tidy ((((S.sq Rw).add tau).add (S.scale (ONE*ONE/p0.a) 56 p0.vary.straight)).straight)
def gauss (R tau T : Q) : Q := S.gexp (((S.sq R).add tau).sub T)
def srcAt (P : Panel) (T Y : Q) (i : ℕ) : Src :=
  let C := cellAt P i
  let R := centred P.S Y C.U
  let m := moments P.S P.MS C R
  ⟨i,R,gauss P.S R C.tau T,m.1,m.2.1,m.2.2⟩
def srcAtF (P : Panel) (T Y : Q) (i : ℕ) : Src :=
  let C := cellAt P i
  (centred P.S Y C.U).force fun R =>
  let m := momentsF P.S P.MS C R
  (gauss P.S R C.tau T).force fun G => m.1.force fun p0 => m.2.1.force fun p1 => m.2.2.force fun p2 =>
  ⟨i,R,G,p0,p1,p2⟩
theorem srcAtF_eq (P : Panel) (T Y : Q) (i : ℕ) : srcAtF P T Y i = srcAt P T Y i := by
  unfold srcAtF srcAt
  simp only [Q.force_eq,momentsF_eq]
def numQ (P : Panel) (win : ℕ) (s : Src) : Q :=
  P.S.mul s.G (bif Nat.beq s.i win then s.p1.neg else
    (P.S.mul ((cellAt P win).U.sub (cellAt P s.i).U) s.p0).sub s.p1)
def denQ (P : Panel) (s : Src) : Q := P.S.mul s.G s.p0
def offQ (P : Panel) (win : ℕ) (hw u : Q) : Q := P.S.tidy (hw.add (u.sub (cellAt P win).U))
def colQ (P : Panel) (win : ℕ) (hw V : Q) (s : Src) : Q :=
  P.S.mul (P.S.mul s.G ((s.p0.add (P.S.mul (offQ P win hw (cellAt P s.i).U)
    ((P.S.mul s.R s.p0).sub s.p1))).add ((P.S.mul s.R s.p1).sub s.p2))) V
def jumpQ (P : Panel) (win : ℕ) (T Y hw V : Q) (f : ℕ) (e : Bool) : Q :=
  let k := knotAt P f e
  P.S.near (bif e then -fifthQ else fifthQ) 62
    (P.S.mul (P.S.mul (gauss P.S (centred P.S Y k.u) k.L T) (offQ P win hw k.u)) V)
def siteQ (P : Panel) (win : ℕ) (Y hw : Q) (i : ℕ) : List Q × ℕ :=
  let C := cellAt P i
  let R := centred P.S Y C.U
  let e := offQ P win hw C.U
  let G := P.S.near unitN 62 (P.S.gexp (P.S.sq R))
  let p0 := (P.S.mul e R).add unitQ
  let p1 := R.sub e
  (series P.S (quarter P.S R) p0 (quarter P.S p1) (P.MT+1) 0 zeroQ zeroQ G,siteTail P.MT C.bz R p0 p1 G)
def siteQF (P : Panel) (win : ℕ) (Y hw : Q) (i : ℕ) : List Q × ℕ :=
  let C := cellAt P i
  (centred P.S Y C.U).force fun R => (offQ P win hw C.U).force fun e =>
  (P.S.near unitN 62 (P.S.gexp (P.S.sq R))).force fun G =>
  ((P.S.mul e R).add unitQ).force fun p0 => (R.sub e).force fun p1 =>
  (quarter P.S R).force fun R4 => (quarter P.S p1).force fun p4 =>
  forceL (series P.S R4 p0 p4 (P.MT+1) 0 zeroQ zeroQ G) fun l =>
  seqN (siteTail P.MT C.bz R p0 p1 G) fun t => (l,t)
theorem siteQF_eq (P : Panel) (win : ℕ) (Y hw : Q) (i : ℕ) :
    siteQF P win Y hw i = siteQ P win Y hw i := by
  unfold siteQF siteQ
  simp only [Q.force_eq,forceL_eq,seqN_eq]
def priceQ (P : Panel) (win : ℕ) (Y hw : Q) (f : ℕ) (e : Bool) : Q :=
  let u := (knotAt P f e).u
  P.S.mul (P.S.near unitN 62 (P.S.gexp (P.S.sq (centred P.S Y u)))) (offQ P win hw u)
def gradQ (P : Panel) (win : ℕ) (Y J hw : Q) (f : ℕ) (e : Bool) (q : Q) : Q :=
  let u := (knotAt P f e).u
  P.S.mul (P.S.mul q ((half P.S (P.S.mul (offQ P win hw u) (centred P.S Y u))).add unitQ)) J

/-- Tests that every omitted term is below one unit. -/
def farOK (P : Panel) (g : Seg) (Y J T hw V : Q) (s : ℕ) : Bool :=
  let v := (V.mag/ONE+1)*4
  let t₁ := (lnTwo (50000*v)+2*(T.dev:ℤ)-2*T.a)*ONE
  let t₂ := lnTwo (50000*s)*ONE
  Nat.ble Y.mag (60*ONE) && Nat.ble J.mag (2*ONE) && Nat.ble hw.mag (20*ONE) &&
    ((List.range P.cells.length).all fun i =>
      (g.near.contains i || (let ρ := gapN Y (cellAt P i).U (cellAt P i).b; decide (t₁+2*(cellAt P i).lx*ONE ≤ ρ*ρ))) &&
      (g.site.contains i || (let ρ := gapN Y (cellAt P i).U (cellAt P i).bz; Nat.ble t₂ (ρ*ρ)))) &&
    ((List.range P.U).all fun c => [false,true].all fun e =>
      let k := knotAt P (cutAt P c) e
      let ρ := gapN Y k.u 0
      (g.src.contains (c,e) || decide (t₁+2*k.lx*ONE ≤ ρ*ρ)) &&
        (g.obs.contains (cutAt P c,e) || Nat.ble t₂ (ρ*ρ)))

def rowTail (P : Panel) (g : Seg) (Y J T hw V : Q) (src : List Src) : RowOut :=
  let d : List (ℕ × Q) := src.map fun s => (s.i,colQ P g.win hw V s)
  let jump : List (ℕ × Q) := g.src.map fun s => (s.1,jumpQ P g.win T Y hw V (cutAt P s.1) s.2)
  let both := g.site.map fun i => siteQ P g.win Y hw i
  let s := ((d.foldl (fun n e => n+e.2.mag) 0)*4+jump.foldl (fun n e => n+e.2.mag) 0)/ONE+2
  ⟨both.map Prod.fst,g.site.map fun i => speeds P d jump i,both.map Prod.snd,
    g.obs.map fun s =>
      let q := priceQ P g.win Y hw s.1 s.2
      (q,speeds P d jump (endAt s.1 s.2),gradQ P g.win Y J hw s.1 s.2 q),
    farOK P g Y J T hw V s⟩

def rowTailF (P : Panel) (g : Seg) (Y J T hw V : Q) (src : List Src) : RowOut :=
  forceD (src.map fun s => (s.i,colQ P g.win hw V s)) fun d =>
  forceD (g.src.map fun s => (s.1,jumpQ P g.win T Y hw V (cutAt P s.1) s.2)) fun jump =>
  let both := g.site.map fun i => siteQF P g.win Y hw i
  let s := ((d.foldl (fun n e => n+e.2.mag) 0)*4+jump.foldl (fun n e => n+e.2.mag) 0)/ONE+2
  ⟨both.map Prod.fst,g.site.map fun i => speeds P d jump i,both.map Prod.snd,
    g.obs.map fun s =>
      (priceQ P g.win Y hw s.1 s.2).force fun q =>
      (q,speeds P d jump (endAt s.1 s.2),gradQ P g.win Y J hw s.1 s.2 q),
    farOK P g Y J T hw V s⟩
theorem rowTailF_eq (P : Panel) (g : Seg) (Y J T hw V : Q) (src : List Src) :
    rowTailF P g Y J T hw V src = rowTail P g Y J T hw V src := by
  unfold rowTailF rowTail
  simp only [forceD_eq,siteQF_eq,Q.force_eq]

def rowCore (P : Panel) (g : Seg) (Y J T : Q) (src : List Src) : RowOut :=
  let num := src.foldl (fun (A : Q) (s : Src) => A.add (numQ P g.win s)) ⟨0,0,0,0,0,16⟩
  let den := src.foldl (fun (A : Q) (s : Src) => A.add (denQ P s)) ⟨0,0,0,0,0,16⟩
  (P.S.tidy den).force fun den => (P.S.inv den).force fun iv =>
  (P.S.mul num iv).force fun hw => (P.S.mul J iv).force fun V =>
  let o := rowTailF P g Y J T hw V src
  match P.S.invOK den with
  | true => o
  | false => ⟨o.site,o.speed,o.rem,o.ends,false⟩

def rowEval (P : Panel) (g : Seg) (j : ℤ) : RowOut :=
  let YJ := shiftRow P j
  YJ.1.force fun Y => YJ.2.force fun J =>
  let W := cellAt P g.win
  (centred P.S Y W.U).force fun Rw =>
  let pw := momentsF P.S P.MS W Rw
  pw.1.force fun p0 => pw.2.1.force fun p1 => pw.2.2.force fun p2 =>
  (tiltT P.S Rw W.tau p0).force fun T =>
  rowCore P g Y J T (g.near.map fun i =>
    bif Nat.beq i g.win then ⟨i,Rw,gauss P.S Rw W.tau T,p0,p1,p2⟩ else srcAtF P T Y i)

/-- Shape of the lists of a segment. -/
def segOK (P : Panel) (g : Seg) : Bool :=
  decide g.near.Nodup && decide g.src.Nodup && (g.near.all fun i => Nat.blt i P.cells.length) &&
    (g.site.all fun i => Nat.blt i P.cells.length) && Nat.blt g.win P.cells.length &&
    (g.obs.all fun s => (List.range P.U).any fun c => Nat.beq (cutAt P c) s.1)

/-! ### Accumulation at scale `2^112` -/
/-- Totals of a segment: for every observed cell and column the raw coefficients and the
remainder; for every observed cut end the raw column sums and the slope sum. -/
structure Total where
  site : List (List (List Q))
  rem : List (List ℕ)
  ends : List (List Q × Q)
  ok : Bool

def forceN {α : Sort*} : List ℕ → (List ℕ → α) → α
  | [],k => k []
  | n::l,k => seqN n fun n => forceN l fun l => k (n::l)
def force2 {α : Sort*} : List (List Q) → (List (List Q) → α) → α
  | [],k => k []
  | P::l,k => forceL P fun P => force2 l fun l => k (P::l)
def force3 {α : Sort*} : List (List (List Q)) → (List (List (List Q)) → α) → α
  | [],k => k []
  | P::l,k => force2 P fun P => force3 l fun l => k (P::l)
def forceM {α : Sort*} : List (List ℕ) → (List (List ℕ) → α) → α
  | [],k => k []
  | P::l,k => forceN P fun P => forceM l fun l => k (P::l)
def forceE {α : Sort*} : List (List Q × Q) → (List (List Q × Q) → α) → α
  | [],k => k []
  | P::l,k => forceL P.1 fun A => P.2.force fun B => forceE l fun l => k ((A,B)::l)

def Total.add (A : Total) (R : RowOut) : Total :=
  ⟨List.zipWith (fun (T : List (List Q)) (p : List Q × List Q) =>
      List.zipWith (fun (t : List Q) (s : Q) => List.zipWith (fun a l => a.add (l.raw s)) t p.1) T p.2)
      A.site (R.site.zip R.speed),
    List.zipWith (fun (T : List ℕ) (p : ℕ × List Q) =>
      List.zipWith (fun a s => a+(p.1*s.mag/ONE+1)) T p.2) A.rem (R.rem.zip R.speed),
    List.zipWith (fun (T : List Q × Q) (p : Q × List Q × Q) =>
      (List.zipWith (fun a s => a.add (p.1.raw s)) T.1 p.2.1,T.2.add p.2.2)) A.ends R.ends,
    A.ok && R.ok⟩

def Total.start (P : Panel) (g : Seg) : Total :=
  ⟨g.site.map fun _ => (List.range P.U).map fun _ => (List.range (P.MT+1)).map fun _ => zeroQ,
    g.site.map fun _ => (List.range P.U).map fun _ => 0,
    g.obs.map fun _ => ((List.range P.U).map fun _ => zeroQ,zeroQ),true⟩

def Total.force {α : Sort*} (A : Total) (k : Total → α) : α :=
  force3 A.site fun s => forceM A.rem fun r => forceE A.ends fun e =>
    match A.ok with
    | true => k ⟨s,r,e,true⟩
    | false => k ⟨s,r,e,false⟩

def forceR {α : Sort*} : List (Q × List Q × Q) → (List (Q × List Q × Q) → α) → α
  | [],k => k []
  | P::l,k => P.1.force fun A => forceL P.2.1 fun B => P.2.2.force fun C =>
      forceR l fun l => k ((A,B,C)::l)
def RowOut.force {α : Sort*} (R : RowOut) (k : RowOut → α) : α :=
  force2 R.site fun s => force2 R.speed fun p => forceN R.rem fun r => forceR R.ends fun e =>
    match R.ok with
    | true => k ⟨s,p,r,e,true⟩
    | false => k ⟨s,p,r,e,false⟩

theorem forceN_eq {α : Sort*} (l : List ℕ) (k : List ℕ → α) : forceN l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons P l ih => rw [forceN,seqN_eq,ih]
theorem force2_eq {α : Sort*} (l : List (List Q)) (k : List (List Q) → α) : force2 l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons P l ih => rw [force2,forceL_eq,ih]
theorem force3_eq {α : Sort*} (l : List (List (List Q))) (k : List (List (List Q)) → α) :
    force3 l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons P l ih => rw [force3,force2_eq,ih]
theorem forceM_eq {α : Sort*} (l : List (List ℕ)) (k : List (List ℕ) → α) : forceM l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons P l ih => rw [forceM,forceN_eq,ih]
theorem forceE_eq {α : Sort*} (l : List (List Q × Q)) (k : List (List Q × Q) → α) :
    forceE l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons P l ih => rw [forceE,forceL_eq,Q.force_eq,ih]
theorem forceR_eq {α : Sort*} (l : List (Q × List Q × Q)) (k : List (Q × List Q × Q) → α) :
    forceR l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons P l ih => rw [forceR,Q.force_eq,forceL_eq,Q.force_eq,ih]
theorem RowOut.force_eq {α : Sort*} (R : RowOut) (k : RowOut → α) : R.force k = k R := by
  obtain ⟨s,p,r,e,o⟩ := R
  unfold RowOut.force
  simp only [force2_eq,forceN_eq,forceR_eq]
  cases o <;> rfl
theorem Total.force_eq {α : Sort*} (A : Total) (k : Total → α) : A.force k = k A := by
  obtain ⟨s,r,e,o⟩ := A
  unfold Total.force
  simp only [force3_eq,forceM_eq,forceE_eq]
  cases o <;> rfl

def run (P : Panel) (g : Seg) : ℕ → ℤ → Total → Total
  | 0,_,A => A
  | n+1,j,A => (rowEval P g j).force fun R => (A.add R).force fun A => run P g n (j+1) A

def Total.close (P : Panel) (A : Total) : Total :=
  ⟨A.site.map fun T => T.map fun l => l.map fun q => P.S.down 56 q,A.rem,
    A.ends.map fun e => (e.1.map fun q => P.S.down 56 q,P.S.tidy e.2),A.ok⟩
def segment (P : Panel) (g : Seg) : Total := (run P g g.n g.j0 (Total.start P g)).close P

/-! ### Equality tests that evaluate each entry once -/
def Q.same (A B : Q) : Bool :=
  decide (A.a = B.a) && decide (A.b = B.b) && decide (A.c = B.c) &&
    Nat.beq A.w B.w && Nat.beq A.z B.z && Nat.beq A.r B.r
def sameL : List Q → List Q → Bool
  | [],[] => true
  | a::l,b::m => a.same b && sameL l m
  | _,_ => false
def same2 : List (List Q) → List (List Q) → Bool
  | [],[] => true
  | a::l,b::m => sameL a b && same2 l m
  | _,_ => false
def same3 : List (List (List Q)) → List (List (List Q)) → Bool
  | [],[] => true
  | a::l,b::m => same2 a b && same3 l m
  | _,_ => false
end W19
