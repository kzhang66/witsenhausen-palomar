module
public import Lean.Elab.Command
public meta import Lean.Elab.Command
public import WitsBounds.GlueK5G1
@[expose] public section
/- Kaiqing Zhang, AI-assisted. Untrusted unpacking of the compact data. Everything it
   produces is submitted to the kernel as ordinary definitions and theorems. -/
namespace ContactsV3.Row.VGenK5G1
open Lean Meta Elab Command

meta def ns : Name := `ContactsV3.Row.FewK5G1P0.Fleet
meta def sm (s : String) : Name := ns ++ Name.mkSimple s
meta def nm (s : String) : Name := ns ++ `V4 ++ Name.mkSimple s
meta def cst (n : Name) : Expr := mkConst n
/- AI-assisted. Divide large literals before stock leanexport decimal conversion.
   All chunks are ordinary kernel operations on naturals. -/
meta partial def lit (n : Nat) : Expr :=
  if n.log2 < 4096 then mkRawNatLit n else
    let b := (n.log2+1)/2
    mkApp2 (mkConst ``Nat.add) (lit (n % 2^b))
      (mkApp2 (mkConst ``Nat.shiftLeft) (lit (n >>> b)) (mkRawNatLit b))
meta def natT : Expr := mkConst ``Nat
meta def cp (s : String) : Name := `ContactsV3.Row.Compact5 ++ s.toName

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

meta def PTT : Expr := mkConst ``Compact5.PT
meta def leaf (n : Name) : Expr := mkApp (mkConst ``Compact5.PT.leaf) (cst n)
/-- levels needed for a number of pages -/
meta def lev (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n-1) + 1
/-- the tree whose page number is read from the lowest bits -/
meta partial def tree (names : Array Expr) (d b k : Nat) : Expr :=
  if d = 0 then (if k < names.size then names[k]! else mkApp (mkConst ``Compact5.PT.leaf) (lit 0)) else
    mkApp2 (mkConst ``Compact5.PT.node) (tree names (d-1) (b+1) k) (tree names (d-1) (b+1) (k+2^b))
meta partial def treePf (Q : Expr) (z : Expr) (names pfs : Array Expr) (d b k : Nat) : Expr :=
  if d = 0 then (if k < names.size then pfs[k]! else z) else
    mkAppN (mkConst ``Compact5.AllR.node) #[Q, tree names (d-1) (b+1) k, tree names (d-1) (b+1) (k+2^b),
      treePf Q z names pfs (d-1) (b+1) k, treePf Q z names pfs (d-1) (b+1) (k+2^b)]

meta def obs : Nat := 3
meta def grd : Expr := cst (`ContactsV3.Row.FewK5G1P0.grid)
meta def lks : Expr := cst (`ContactsV3.Row.FewK5G1P0.links)
meta def QS (i : Nat) : Expr := mkApp2 (mkConst ``Compact5.SOb) grd (lit i)
meta def QN (i : Nat) : Expr := mkApp (cst (nm "Q4")) (lit i)
meta def allR (q t : Expr) : Expr := mkApp2 (mkConst ``Compact5.AllR) q t
meta def natList (l : List Expr) : Expr :=
  l.foldr (fun a r => mkApp3 (mkConst ``List.cons [Level.zero]) natT a r) (mkApp (mkConst ``List.nil [Level.zero]) natT)
meta def tt : Expr := mkConst ``Bool.true
meta def rflB : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) tt
meta def isT (b : Expr) : Expr := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) b tt

/-! ### fixed data of a site -/
meta def yPTT : Expr := mkConst ``Compact5.Vec.YT4
meta def yleaf (n : Name) : Expr := mkApp (mkConst ``Compact5.Vec.YT4.leaf) (cst n)
/-- ylevels needed for a number of pages -/
meta partial def ytree (names : Array Expr) (d b k : Nat) : Expr :=
  if d = 0 then (if k < names.size then names[k]! else mkApp (mkConst ``Compact5.Vec.YT4.leaf) (lit 0)) else
    mkApp2 (mkConst ``Compact5.Vec.YT4.node) (ytree names (d-1) (b+1) k) (ytree names (d-1) (b+1) (k+2^b))
meta partial def ytreePf (Q : Expr) (z : Expr) (names pfs : Array Expr) (d b k : Nat) : Expr :=
  if d = 0 then (if k < names.size then pfs[k]! else z) else
    mkAppN (mkConst ``Compact5.Vec.AllY.node) #[Q, ytree names (d-1) (b+1) k, ytree names (d-1) (b+1) (k+2^b),
      ytreePf Q z names pfs (d-1) (b+1) k, ytreePf Q z names pfs (d-1) (b+1) (k+2^b)]

meta def yallR (q t : Expr) : Expr := mkApp2 (mkConst ``Compact5.Vec.AllY) q t

meta def ones : Nat := 0x1000000000001000000000001000000000001
meta def diff (x y : Nat) : Nat :=
  let d := (ones <<< 47) + y - x
  d &&& (0x7fffffffffff * ((d >>> 47) &&& ones))

elab "#k5g1vec_site " it:num : command => liftTermElabM do
  let i := it.getNat
  let mut fee := Array.replicate 44 0
  let mut words := #[]
  for tag in #["0","13","M13","0"] do
    let base := `ContactsV3.Row ++ Name.mkSimple ("FewK5G1P" ++ tag)
    let word ← valOf (mkApp (cst (base ++ `linkWord)) (lit i))
    let j := words.size
    words := words.push word
    for a in [0:44] do
      let m ← valOf (mkAppN (mkConst ``Row.movement) #[cst (base ++ `grid),lit i,lit a])
      fee := fee.modify a (· + (m <<< (48*j)))
  addD (nm s!"fee{i}") natT (lit fee[43]!)
  let mut rows := #[]
  for x in [0:44] do
    let mut e := #[]
    for a in [0:43] do
      let mut pay := fee[a]!
      if i > 0 && x < 43 && a ≤ x && x ≤ a+4 then
        for j in [0:4] do
          let val := (words[j]! >>> (40*(5*x+(x-a)))) % 2^40
          pay := pay + (val <<< (48*j))
      e := e.push pay
    let n := nm s!"rw{i}_{x}"
    addD n natT (lit (pack 192 e 0 43))
    rows := rows.push (leaf n)
  addD (nm s!"siteRows{i}") PTT (tree rows 6 0 0)
  addT (nm s!"rowsOK{i}") (isT (mkApp2 (cst (nm "rows4")) (lit i) (cst (nm s!"siteRows{i}")))) rflB

meta def recsOf (width : Nat) (n : Name) : MetaM (Array Nat) := do
  let some (.defnInfo d) := (← getEnv).find? n | throwError "missing {n}"
  let v ← valOf d.value
  let c := (Nat.log2 v + width)/width
  if v = 0 then return #[]
  -- cut into groups first, so that the shifts stay short
  let mut out := #[]
  for a in [0:(c+63)/64] do
    let w := (v >>> (width*64*a)) % 2^(width*64)
    for b in [0:min 64 (c-64*a)] do out := out.push ((w >>> (width*b)) % 2^width)
  return out

meta partial def table (pre : String) (i : Nat) : MetaM (Std.HashMap Key (Nat × Nat)) := do
  let nm := if pre == "S" then sm else nm
  let mut c := 0
  while (← getEnv).contains (nm s!"{pre}{i}_{c}") do c := c+1
  let l := lev c
  let mut h : Std.HashMap Key (Nat × Nat) := {}
  for j in [0:c] do
    let r ← recsOf (if pre == "S" then 168 else 320) (nm s!"{pre}{i}_{j}")
    for k in [0:r.size] do
      let x := r[k]!
      let v := x >>> 128
      if v > 0 then
        let q := key (x % 2^128)
        match h[q]? with
        | some (w,_) => if v > w then h := h.insert q (v, k*2^l+j)
        | none => h := h.insert q (v, k*2^l+j)
  return h

/- Kaiqing Zhang, AI-assisted. All choices below are untrusted. Only page theorems
   with their original kernel checks can certify the computed lower bounds. -/
/- Reinflate the action hint before the original page construction. The returned
   bytes are input to the generator only. No property is assumed of this data. -/
meta def inflate (raw : ByteArray) : ByteArray := Id.run do
  let reader : RM ByteArray := do
    let n ← bits 24
    let mut out := ByteArray.emptyWithCapacity n
    let mut last := 0
    let alphabet := "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789+/".toUTF8
    while out.size < n do
      if (← bits 1) == 0 then
        let c ← bits 6
        out := out.push (alphabet.get! c)
      else
        let len := (← gam) + 4
        if (← bits 1) == 0 then
          let k ← bits 5
          last := 2^k + (← bits k)
        for _ in [0:len] do
          let c := out.get! (out.size-last)
          out := out.push c
    return out
  return (reader.run {s:=raw}).1

meta def unpackHints (i : Nat) : MetaM (Array Nat) := do
  let mut a := #[]
  let mut j := 0
  while (← getEnv).contains (nm s!"Hx{i}_{j}") do
    let some (.defnInfo d) := (← getEnv).find? (nm s!"Hx{i}_{j}") | throwError "missing hint"
    let .lit (.natVal n) := d.value | throwError "bad hint encoding"
    for k in [0:n.log2/184] do
      a := a.push ((n >>> (184*k)) % 2^184)
    j := j+1
  return a

meta def candidates (a : Array Nat) : Array Nat := Id.run do
  let mut bins : Array (Array Nat) := Array.replicate 43 #[]
  for r in a do
    let p := (r % 2^120) * 256
    let mut m := r >>> 128
    while m > 0 do
      let x := m.log2
      m := m - 2^x
      bins := bins.modify x (fun v => v.push (p+x+1))
  let mut out := #[0]
  for bin in bins do
    let mut last := 0
    for y in bin do
      let diff := last ^^^ y
      if diff != 0 then
        let common := (diff - (diff &&& (diff-1))).log2 / 8
        for l in [common:y.log2/8+1] do out := out.push (y % 2^(8*l+8))
        last := y
  return out

meta def actPlan (ps : Array Nat) : RM (Array Nat) := do
  let mut out := #[]
  for p in ps do
    if (← bits 1) == 1 then
      let c ← gam
      let mut m := 0
      let mut x := 0
      for j in [0:c] do
        let z ← if j = 0 then bits 6 else gam
        x := if j = 0 then z else x+1+z
        m := m + 2^x
      out := out.push (p + (m <<< 128))
  return out

elab "#k5g1vec_plan " it:num cnt:num size:num s:str : command => liftTermElabM do
  let i := it.getNat
  let hist ← if i = 0 then pure #[] else unpackHints (i-1)
  let ps := candidates hist
  unless ps.size == size.getNat do throwError "wrong predicted size {ps.size}"
  let (a,_) := (actPlan ps).run {s := inflate s.getString.toUTF8}
  unless a.size == cnt.getNat do throwError "wrong plan size {a.size}"
  for j in [0:(a.size+255)/256] do
    let b := j*256; let e := min a.size (b+256)
    addD (nm s!"Hx{i}_{j}") natT (mkRawNatLit ((pack 184 a b e) + 2^(184*(e-b))))

structure StepW where
  p : Nat
  dep : Nat
  ws : Array Nat
  recd : Nat
  codes : Array Nat
meta instance : Inhabited StepW := ⟨⟨0,0,#[],0,#[]⟩⟩

meta def calcPlan (a rows : Array Nat) (ys sc : Std.HashMap Key (Nat × Nat)) (mv : Nat) :
    Array (Array Nat × Array Nat) := Id.run do
  let KF : Nat := 0x423e3a36322e2a26221e1a16120e0a06
  let ON : Nat := 0x1010101010101010101010101010101
  let init := (Array.replicate 44 0).set! 43 (mv + (ys[key 0]?.getD (0,0)).1)
  let mut st : Array StepW := #[⟨0,0,init,0,#[]⟩]
  let mut pages := #[]
  let mut recs := #[]
  let mut tk := #[]
  let mut cost := 0
  for item in a do
    let p := item % 2^128
    let dep := if p = 0 then 0 else Nat.log2 p / 8 + 1
    let mut pops := 0
    while st.back!.dep > dep || p % 256^st.back!.dep != st.back!.p do
      st := st.pop; pops := pops+1
    if cost >= 1000 then
      pages := pages.push (recs,tk)
      cost := 0
      recs := #[]; tk := #[]; pops := 0
      for t in [1:st.size] do
        recs := recs.push st[t]!.recd
        tk := tk ++ st[t]!.codes
    let mut w := st.back!.ws
    let x := if dep == 0 then 43 else (p%256)-1
    if dep == 1 then
      for t in [0:x-4] do w := w.set! t (ones*0x7fffffffffff)
    let mut mask := item >>> 128
    let mut body := #[]
    while mask > 0 do
      let act := mask.log2
      mask := mask - 2^act
      let py := (p*256+act+1) % 2^128
      let mut depth := min (dep+1) 16
      let mut hitY := ys[key py]?
      while depth > 0 && hitY.isNone do
        depth := depth-1
        hitY := ys[key (py % 256^depth)]?
      let (yv,y) := hitY.getD (0,0x3fffff)
      let g := KF + act*ON - p
      let mut m := 0
      while m < dep && ((g >>> (8*m)) % 256 - 1)*obs < 165 do m := m+1
      let hit := sc[key (g % 256^m)]?
      let (sv,s) := hit.getD (0,0x7fffff)
      if hit.isNone then m := 0
      let pay := (rows[x]! >>> (192*act)) % 2^192
      w := w.set! act (w[act]! + diff w[act]! (pay+sv*ones+yv))
      body := body.push (act + 64*m + 2048*y + (s <<< 33) + (depth <<< 56))
    let v := w.foldl (fun best cost => best - diff cost best) (ones*(2^40-1))
    let r := p + (v <<< 128)
    let head := 32*dep + 1024*(if dep = 1 then 1 else 0) + 2048*body.size
    let codes := #[head] ++ body
    st := st.push ⟨p,dep,w,r,codes⟩
    recs := recs.push r
    tk := (tk.push (head+pops)) ++ body
    cost := cost + codes.size
  return pages.push (recs,tk)

elab "#k5g1vec_calc " it:num cnt:num : command => liftTermElabM do
  let i := it.getNat
  let ys ← table "N" (i+1)
  let sc ← table "S" i
  let mv ← valOf (cst (nm s!"fee{i}"))
  let mut rows := #[]
  for x in [0:44] do rows := rows.push (← valOf (cst (nm s!"rw{i}_{x}")))
  addD (nm s!"vs{i}") natT (lit (mv + (ys[key 0]?.getD (0,0)).1))
  let pages := calcPlan (← unpackHints i) rows ys sc mv
  let l := pages.size
  unless cnt.getNat == l do throwError "unexpected pages {l}"
  for j in [0:l] do
    let (recs,tk) := pages[j]!
    addD (nm s!"N{i}_{j}") natT (lit (pack 320 recs 0 recs.size))
    addD (nm s!"Tk{i}_{j}") natT (lit (pack 64 tk 0 tk.size))
    addD (nm s!"Cnt{i}_{j}") natT (lit recs.size)
  addD (nm s!"NT{i}") yPTT (ytree ((Array.range l).map fun j => yleaf (nm s!"N{i}_{j}")) (lev l) 0 0)

meta def none' : Nat := 2^40
meta def names (pre : String) (i : Nat) : MetaM (Array Expr) := do
  let mut c := 0
  let mut o := #[]
  while (← getEnv).contains (sm s!"{pre}{i}_{c}") do o := o.push (leaf (sm s!"{pre}{i}_{c}")); c := c+1
  return o
meta def ynames (pre : String) (i : Nat) : MetaM (Array Expr) := do
  let mut c := 0
  let mut o := #[]
  while (← getEnv).contains (nm s!"{pre}{i}_{c}") do o := o.push (yleaf (nm s!"{pre}{i}_{c}")); c := c+1
  return o
meta def levels (nms : Array Expr) (l : Nat) : Array (Array Expr) := Id.run do
  let mut o : Array (Array Expr) := #[(Array.range (2^l)).map fun k =>
    if k < nms.size then nms[k]! else mkApp (mkConst ``Compact5.PT.leaf) (lit 0)]
  for t in [0:l] do
    let s := l-1-t
    let below := o.back!
    o := o.push ((Array.range (2^s)).map fun b => mkApp2 (mkConst ``Compact5.PT.node) below[b]! below[b+2^s]!)
  return o.reverse
/-- the proof for one page out of the proof for the tree, with shared steps -/
meta partial def pick (Q h : Expr) (lv : Array (Array Expr)) (s b : Nat) : StateM (Std.HashMap (Nat × Nat) Expr) Expr := do
  if s = 0 then return h
  if let some p := (← get)[(s,b)]? then return p
  let b0 := b % 2^(s-1)
  let up ← pick Q h lv (s-1) b0
  let p := mkAppN (mkConst (if b < 2^(s-1) then ``Compact5.AllR.fst else ``Compact5.AllR.snd))
    #[Q, lv[s]![b0]!, lv[s]![b0+2^(s-1)]!, up]
  modify fun m => m.insert (s,b) p
  return p

/-- one leaf with the runs of records used by a page -/
meta def smallLeaf (Q z h : Expr) (nms : Array Expr) (lv : Array (Array Expr)) (l gap : Nat) (used : Array Nat) :
    Expr × Expr × Std.HashMap Nat Nat × Nat := Id.run do
  let us := (used.filter (· != none')).map fun y => ((y % 2^l), y / 2^l)
  let us := us.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  let mut runs : Array (Nat × Nat × Nat) := #[]
  for (q,k) in us do
    match runs.back? with
    | some (q',a,c) => if q = q' && k < a+c+gap then runs := runs.pop.push (q,a,max c (k+1-a)) else runs := runs.push (q,k,1)
    | none => runs := runs.push (q,k,1)
  let mut memo : Std.HashMap (Nat × Nat) Expr := {}
  let mut off := 0
  let mut start : Array Nat := #[]
  for (_,_,c) in runs do start := start.push off; off := off+c
  let mut e := lit 0
  let mut p := z
  for t in [0:runs.size] do
    let (q,a,c) := runs[runs.size-1-t]!
    let w := nms[q]!.appArg!
    let (pq,memo') := (pick Q h lv l q).run memo
    memo := memo'
    p := mkAppN (mkConst ``Compact5.AllR.joinMask) #[Q,w,e,lit a,lit c,pq,p]
    e := mkApp4 (mkConst ``Compact5.joinMask) w (lit a) (lit c) e
  let mut m : Std.HashMap Nat Nat := {}
  m := m.insert none' off
  let mut t := 0
  for (q,k) in us do
    while runs[t]!.1 != q || k ≥ runs[t]!.2.1 + runs[t]!.2.2 do t := t+1
    m := m.insert (k*2^l+q) (start[t]! + (k - runs[t]!.2.1))
  return (mkApp (mkConst ``Compact5.PT.leaf) e, p, m, runs.size)


meta def ylevels (nms : Array Expr) (l : Nat) : Array (Array Expr) := Id.run do
  let mut o : Array (Array Expr) := #[(Array.range (2^l)).map fun k =>
    if k < nms.size then nms[k]! else mkApp (mkConst ``Compact5.Vec.YT4.leaf) (lit 0)]
  for t in [0:l] do
    let s := l-1-t
    let below := o.back!
    o := o.push ((Array.range (2^s)).map fun b => mkApp2 (mkConst ``Compact5.Vec.YT4.node) below[b]! below[b+2^s]!)
  return o.reverse
/-- the proof for one page out of the proof for the ytree, with shared steps -/
meta partial def ypick (Q h : Expr) (lv : Array (Array Expr)) (s b : Nat) : StateM (Std.HashMap (Nat × Nat) Expr) Expr := do
  if s = 0 then return h
  if let some p := (← get)[(s,b)]? then return p
  let b0 := b % 2^(s-1)
  let up ← ypick Q h lv (s-1) b0
  let p := mkAppN (mkConst (if b < 2^(s-1) then ``Compact5.Vec.AllY.fst else ``Compact5.Vec.AllY.snd))
    #[Q, lv[s]![b0]!, lv[s]![b0+2^(s-1)]!, up]
  modify fun m => m.insert (s,b) p
  return p

/-- one yleaf with the runs of records used by a page -/
meta def ysmallLeaf (Q z h : Expr) (nms : Array Expr) (lv : Array (Array Expr)) (l gap : Nat) (used : Array Nat) :
    Expr × Expr × Std.HashMap Nat Nat × Nat := Id.run do
  let us := (used.filter (· != none')).map fun y => ((y % 2^l), y / 2^l)
  let us := us.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  let mut runs : Array (Nat × Nat × Nat) := #[]
  for (q,k) in us do
    match runs.back? with
    | some (q',a,c) => if q = q' && k < a+c+gap then runs := runs.pop.push (q,a,max c (k+1-a)) else runs := runs.push (q,k,1)
    | none => runs := runs.push (q,k,1)
  let mut memo : Std.HashMap (Nat × Nat) Expr := {}
  let mut off := 0
  let mut start : Array Nat := #[]
  for (_,_,c) in runs do start := start.push off; off := off+c
  let mut e := lit 0
  let mut p := z
  for t in [0:runs.size] do
    let (q,a,c) := runs[runs.size-1-t]!
    let w := nms[q]!.appArg!
    let (pq,memo') := (ypick Q h lv l q).run memo
    memo := memo'
    p := mkAppN (mkConst ``Compact5.Vec.AllY.joinMask) #[Q,w,e,lit a,lit c,pq,p]
    e := mkApp4 (mkConst ``Compact5.Vec.joinMask4) w (lit a) (lit c) e
  let mut m : Std.HashMap Nat Nat := {}
  m := m.insert none' off
  let mut t := 0
  for (q,k) in us do
    while runs[t]!.1 != q || k ≥ runs[t]!.2.1 + runs[t]!.2.2 do t := t+1
    m := m.insert (k*2^l+q) (start[t]! + (k - runs[t]!.2.1))
  return (mkApp (mkConst ``Compact5.Vec.YT4.leaf) e, p, m, runs.size)


elab "#k5g1vec_worker " it:num j0:num count:num : command => liftTermElabM do
  let i := it.getNat
  let YE := cst (nm s!"NT{i+1}"); let SE := cst (sm s!"ST{i}")
  let vs := cst (nm s!"vs{i}")
  let aY := yallR (QN (i+1)) YE; let aS := allR (QS i) SE
  let yn ← ynames "N" (i+1); let sn ← names "S" i
  let yl := lev yn.size; let sl := lev sn.size
  let yv := ylevels yn yl; let sv := levels sn sl
  for j in [j0.getNat:j0.getNat+count.getNat] do
    let v ← valOf (cst (nm s!"Tk{i}_{j}"))
    let n ← valOf (cst (nm s!"Cnt{i}_{j}"))
    let mut us3 : Array (Nat ⊕ (Nat × Nat × Nat × Nat)) := #[]
    let mut rem := 0
    let mut t := 0
    let mut left := n
    while left > 0 || rem > 0 do
      let tk := (v >>> (64*t)) % 2^64
      t := t+1
      if rem == 0 then
        left := left-1
        rem := tk >>> 11
        us3 := us3.push (.inl tk)
      else
        rem := rem-1
        let y := (tk >>> 11) % 2^22
        let depth := tk >>> 56
        let x := (tk >>> 33) % 2^23
        us3 := us3.push (.inr (tk%64+2048*depth,(tk >>> 6)%32,if y == 0x3fffff then none' else y,if x == 0x7fffff then none' else x))
    let y0 := if yn.isEmpty then none' else 0
    let (yT,yP,yc,yr) := ysmallLeaf (QN (i+1)) (mkApp (cst (nm "zero4")) (lit (i+1))) (mkBVar 1) yn yv yl 6
      ((us3.filterMap fun | .inr (_,_,y,_) => some y | _ => none) ++ #[y0,y0])
    let (sT,sP,sc',sr) := smallLeaf (QS i) (mkApp (mkConst ``FewK5G1P0.Fleet.scatZero) (lit i)) (mkBVar 0) sn sv sl 6
      (us3.filterMap fun | .inr (_,_,_,x) => some x | _ => none)
    let mut tk : Array Nat := #[]
    for x in us3 do
      match x with
      | .inl h => tk := tk.push h
      | .inr (a,m,y,x) =>
        let y := yc[y]!; let x := sc'[x]!
        if y ≥ 2^18 || x ≥ 2^22 then throwError "index too long"
        tk := tk.push (a + 64*m + 65536*y + x <<< 34)
    let y0 := yc[y0]!
    let N := cst (nm s!"N{i}_{j}")
    let pf := mkAppN (cst (nm "page4")) #[lit i, cst (nm s!"siteRows{i}"), yT, sT,
      rflB, cst (nm s!"rowsOK{i}"), yP, sP, vs, lit y0, lit (pack 56 tk 0 tk.size), N,
      lit n, rflB, rflB]
    addT (nm s!"n{i}_{j}") (mkForall `hY .default aY (mkForall `hS .default aS (yallR (QN i) (yleaf (nm s!"N{i}_{j}")))))
      (mkLambda `hY .default (yallR (QN (i+1)) yv[0]![0]!) (mkLambda `hS .default (allR (QS i) sv[0]![0]!) pf))

/-- one site, from the next one -/
elab "#k5g1vec_layer " it:num cnt:num : command => liftTermElabM do
  let i := it.getNat; let c := cnt.getNat
  let aY := yallR (QN (i+1)) (cst (nm s!"NT{i+1}"))
  let nms := (Array.range c).map fun j => yleaf (nm s!"N{i}_{j}")
  let pfs := (Array.range c).map fun j => mkApp2 (cst (nm s!"n{i}_{j}")) (mkBVar 0) (cst (sm s!"sAll{i}"))
  addT (nm s!"layer{i}") (mkForall `hY .default aY (yallR (QN i) (cst (nm s!"NT{i}"))))
    (mkLambda `hY .default aY (ytreePf (QN i) (mkApp (cst (nm "zero4")) (lit i)) nms pfs (lev c) 0 0))
end ContactsV3.Row.VGenK5G1
