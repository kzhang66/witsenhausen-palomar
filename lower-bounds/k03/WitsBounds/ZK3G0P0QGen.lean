module
public import Lean.Elab.Command
public meta import Lean.Elab.Command
public import WitsBounds.ZK3G0P0QK3
@[expose] public section
/- Kaiqing Zhang, AI-assisted. Untrusted unpacking of the compact data. Everything it
   produces is submitted to the kernel as ordinary definitions and theorems. -/
namespace ContactsV3.Row.ZK3G0P0QGen
open Lean Meta Elab Command

meta def ns : Name := `ContactsV3.Row.FewK3G0P0.Fleet
meta def nm (s : String) : Name := ns ++ Name.mkSimple s
meta def cst (n : Name) : Expr := mkConst n
/- AI-assisted. Divide large literals before stock leanexport decimal conversion.
   All chunks are ordinary kernel operations on naturals. -/
meta partial def lit (n : Nat) : Expr :=
  if n.log2 < 4096 then mkRawNatLit n else
    let b := (n.log2+1)/2
    mkApp2 (mkConst ``Nat.add) (lit (n % 2^b))
      (mkApp2 (mkConst ``Nat.shiftLeft) (lit (n >>> b)) (mkRawNatLit b))
meta def natT : Expr := mkConst ``Nat
meta def cp (s : String) : Name := `ContactsV3.Row.Compact3 ++ s.toName

meta def addD (n : Name) (t v : Expr) : MetaM Unit :=
  addDecl (forceExpose := true) (.defnDecl {name := n, type := t, value := v, levelParams := [], hints := .abbrev, safety := .safe})
meta def addT (n : Name) (t v : Expr) : MetaM Unit :=
  addDecl (.thmDecl {name := n, type := t, value := v, levelParams := []})

/-- value of a closed numerical term, by the kernel evaluator -/
meta def valOf (e : Expr) : MetaM Nat := do
  match Kernel.whnf (← getEnv) {} e with
  | .ok (.lit (.natVal n)) => return n
  | .ok (.const ``Nat.zero _) => return 0
  | _ => throwError "no value for {e}"

/-! bit reader, six bits a character, low bits first -/
structure Rd where
  s : ByteArray
  p : Nat := 0
meta def dig (c : UInt8) : Nat :=
  let c := c.toNat
  if c ≥ 97 then c-97 else if c ≥ 65 then c-65+26 else if c ≥ 48 then c-48+52 else if c == 43 then 62 else 63
abbrev RM := StateM Rd
meta partial def bits (k : Nat) : RM Nat := fun r => Id.run do
  let mut out := 0; let mut got := 0; let mut p := r.p
  while got < k do
    let o := p % 6
    let take := min (6-o) (k-got)
    let v := (dig (r.s.get! (p/6)) >>> o) % (2^take)
    out := out + v <<< got
    got := got+take; p := p+take
  return (out,{r with p})
meta partial def una (acc : Nat := 0) : RM Nat := do
  if (← bits 1) == 1 then return acc else una (acc+1)
/-- Elias gamma, for numbers from zero -/
meta def gam : RM Nat := do let k ← una; let r ← bits k; return 2^k + r - 1

/-- numbers of fixed width into one number, lowest first -/
meta partial def pack (w : Nat) (a : Array Nat) (lo hi : Nat) : Nat :=
  if hi ≤ lo then 0 else if hi = lo+1 then a[lo]! else
    let m := (lo+hi)/2; pack w a lo m + (pack w a m hi) <<< (w*(m-lo))

abbrev Key := UInt64 × UInt64
meta def key (p : Nat) : Key := ((p % 2^64).toUInt64, (p >>> 64).toUInt64)

meta def PTT : Expr := mkConst ``Compact3.PT
meta def leaf (n : Name) : Expr := mkApp (mkConst ``Compact3.PT.leaf) (cst n)
/-- levels needed for a number of pages -/
meta def lev (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n-1) + 1
/-- the tree whose page number is read from the lowest bits -/
meta partial def tree (names : Array Expr) (d b k : Nat) : Expr :=
  if d = 0 then (if k < names.size then names[k]! else mkApp (mkConst ``Compact3.PT.leaf) (lit 0)) else
    mkApp2 (mkConst ``Compact3.PT.node) (tree names (d-1) (b+1) k) (tree names (d-1) (b+1) (k+2^b))
meta partial def treePf (Q : Expr) (z : Expr) (names pfs : Array Expr) (d b k : Nat) : Expr :=
  if d = 0 then (if k < names.size then pfs[k]! else z) else
    mkAppN (mkConst ``Compact3.AllR.node) #[Q, tree names (d-1) (b+1) k, tree names (d-1) (b+1) (k+2^b),
      treePf Q z names pfs (d-1) (b+1) k, treePf Q z names pfs (d-1) (b+1) (k+2^b)]

meta def obs : Nat := 3
meta def grd : Expr := cst (`ContactsV3.Row.FewK3G0P0.grid)
meta def lks : Expr := cst (`ContactsV3.Row.FewK3G0P0.links)
meta def QS (i : Nat) : Expr := mkApp2 (mkConst ``Compact3.SOb) grd (lit i)
meta def QN (i : Nat) : Expr := mkApp3 (mkConst ``Compact3.Ob) grd lks (lit i)
meta def allR (q t : Expr) : Expr := mkApp2 (mkConst ``Compact3.AllR) q t
meta def natList (l : List Expr) : Expr :=
  l.foldr (fun a r => mkApp3 (mkConst ``List.cons [Level.zero]) natT a r) (mkApp (mkConst ``List.nil [Level.zero]) natT)
meta def tt : Expr := mkConst ``Bool.true
meta def rflB : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) tt
meta def isT (b : Expr) : Expr := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) b tt

/-! ### fixed data of a site -/
/-- the stream words as plain numbers -/
elab "#zk3g0p0q_words" : command => liftTermElabM do
  for j in [0:55] do
    addD (nm s!"Pw{j}") natT (lit (← valOf (mkApp (cst (`ContactsV3.Row.FewK3G0P0.P)) (lit j))))

elab "#zk3g0p0q_site " it:num : command => liftTermElabM do
  let i := it.getNat
  let v ← valOf (cst (nm s!"Pw{i}"))
  -- words of the earlier sites
  let ps := (List.range (min i 16)).map fun d => cst (nm s!"Pw{i-(d+1)}")
  let lN := mkApp (mkConst ``List [Level.zero]) natT
  addD (nm s!"ps{i}") lN (natList ps)
  let w := lit (2^96)
  let blk := mkConst ``Compact3.Blk
  let mut fs := mkApp (mkConst ``List.nil [Level.zero]) blk
  let vE := cst (nm s!"Pw{i}")
  let mut pf := mkApp (mkConst ``FewK3G0P0.Fleet.blocks_end) vE
  for k in [0:25] do
    let cellE (t : Nat) : Expr :=
      let at_ (x : Expr) := mkApp2 (mkConst ``Nat.land) (mkApp2 (mkConst ``Nat.shiftRight) x (lit (96*t))) (lit (2^96-1))
      let b := at_ (mkBVar 1); let m := at_ (mkBVar 0)
      let z := lit ((v >>> (96*t)) % 2^96)
      let mul := mkApp2 (mkConst ``Nat.mul); let div := mkApp2 (mkConst ``Nat.div)
      div (mul m (div (mul m z) (mkApp2 (mkConst ``Nat.add) z b))) b
    let mut body := cellE (8*k)
    for r in [1:8] do body := mkApp2 (mkConst ``Nat.add) (cellE (8*k+r)) body
    let f := nm s!"bl{i}_{k}"
    addD f blk (mkLambda `B .default natT (mkLambda `M .default natT body))
    let fe := cst f
    let ap := mkApp2 fe (mkBVar 1) (mkBVar 0)
    let rhs := mkAppN (mkConst ``FewK3G0P0.Fleet.altBlock) #[vE, lit k, mkBVar 1, mkBVar 0]
    let st := mkForall `B .default natT (mkForall `M .default natT (mkApp3 (mkConst ``Eq [Level.one]) natT ap rhs))
    let th := nm s!"bk{i}_{k}"
    addT th st (mkLambda `B .default natT (mkLambda `M .default natT (mkApp2 (mkConst ``Eq.refl [Level.one]) natT ap)))
    pf := mkAppN (mkConst ``FewK3G0P0.Fleet.blocks_step) #[vE, lit k, fe, fs, cst th, pf]
    fs := mkApp3 (mkConst ``List.cons [Level.zero]) blk fe fs
  addD (nm s!"fs{i}") (mkApp (mkConst ``List [Level.zero]) blk) fs
  addT (nm s!"bk{i}") (mkApp3 (mkConst ``Compact3.BlocksOK) vE (lit 25) (cst (nm s!"fs{i}"))) pf
/-! ### scatter pages -/
structure SF where
  (q B M acc k dep : Nat)
meta instance : Inhabited SF := ⟨⟨0,0,0,0,0,0⟩⟩

/-- one block, computed outside the kernel -/
meta def blockV (vs : Array Nat) (B M k : Nat) : Nat := Id.run do
  let B := (B >>> (768*k)) % 2^768
  let M := (M >>> (768*k)) % 2^768
  let mut s := 0
  for r in [0:8] do
    let b := (B >>> (96*r)) % 2^96
    let m := (M >>> (96*r)) % 2^96
    let v := vs[8*k+r]!
    s := s + (m * (m*v/(v+b)))/b
  return s

/-- page text: for every listed gap word the number of letters kept, the new letters, and
    the block at which its sum stops (or none, for an inner word) -/
meta partial def scatPage (vs : Array Nat) (ps : Array Nat) : RM (Array Nat × Array Nat) := do
  let n ← bits 16
  let mut st : Array SF := #[⟨0,0,0,0,25,0⟩]
  let mut path : Array Nat := #[]          -- gaps
  let mut pend : Array Nat := #[]          -- final block for every open word
  let mut tks : Array Nat := #[]
  let mut recs : Array Nat := #[]
  let adv (f : SF) (k' : Nat) : SF := Id.run do
    let mut f := f
    while f.k > k' do f := {f with acc := f.acc + blockV vs f.B f.M (f.k-1), k := f.k-1}
    return f
  let close (st pend tks recs) : Array SF × Array Nat × Array Nat × Array Nat :=
    let f := st.back!; let e := pend.back!
    let f' := adv f e
    (st.pop, pend.pop, tks.push (1 + 2*(f.k-f'.k)), recs.push (f.q + ((f'.acc*2890000000) >>> 56) <<< 128))
  for _ in [0:n] do
    let drop ← gam
    for _ in [0:drop] do
      (st,pend,tks,recs) := close st pend tks recs
      path := path.pop
    let gap ← bits 7
    let e ← bits 5
    let f := st.back!
    let need := (199 - gap*obs + 7)/8
    let f' := adv f (min f.k need)
    tks := tks.push (2*(f.k-f'.k) + 64*gap)
    let X := ps[f.dep]! >>> (96*gap*obs)
    st := (st.pop.push f').push ⟨f.q + (gap+1)*256^f.dep, X+f.B, gap*X+f.M, f'.acc, f'.k, f.dep+1⟩
    path := path.push gap; pend := pend.push e
  while pend.size > 0 do
    (st,pend,tks,recs) := close st pend tks recs
  return (tks,recs)

/-- pages of scatter charges of one site, numbered from a given start -/
elab "#zk3g0p0q_scat " it:num j0:num ss:str* : command => liftTermElabM do
  let i := it.getNat
  let vi ← valOf (cst (nm s!"Pw{i}"))
  let vs := (Array.range 200).map fun t => (vi >>> (96*t)) % 2^96
  let mut ps := #[]
  for d in [0:min i 16] do ps := ps.push (← valOf (cst (nm s!"Pw{i-(d+1)}")))
  let mut j := j0.getNat
  for s in ss do
    let ((tks,recs),_) := (scatPage vs ps).run {s := s.getString.toUTF8}
    let N := nm s!"S{i}_{j}"
    addD N natT (lit (pack 168 recs 0 recs.size))
    let T := lit (pack 16 tks 0 tks.size)
    let vE := cst (nm s!"Pw{i}"); let psE := cst (nm s!"ps{i}"); let fsE := cst (nm s!"fs{i}")
    let pf := mkAppN (mkConst ``FewK3G0P0.Fleet.scatPage) #[lit i, vE, psE, fsE, rflB, rflB, rflB,
      cst (nm s!"bk{i}"), T, cst N, lit recs.size, lit tks.size, rflB]
    addT (nm s!"s{i}_{j}") (allR (QS i) (leaf N)) pf
    j := j+1

/-- the finished scatter table of a site -/
elab "#zk3g0p0q_scat_all " it:num cnt:num : command => liftTermElabM do
  let i := it.getNat; let c := cnt.getNat
  let nms := (Array.range c).map fun j => leaf (nm s!"S{i}_{j}")
  let pfs := (Array.range c).map fun j => cst (nm s!"s{i}_{j}")
  addD (nm s!"ST{i}") PTT (tree nms (lev c) 0 0)
  addT (nm s!"sAll{i}") (allR (QS i) (cst (nm s!"ST{i}")))
    (treePf (QS i) (mkApp (mkConst ``FewK3G0P0.Fleet.scatZero) (lit i)) nms pfs (lev c) 0 0)

end ContactsV3.Row.ZK3G0P0QGen
