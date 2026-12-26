/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.C0_M
public import WitsBenchmark.PRow
public import WitsBenchmark.PL1
public import WitsBenchmark.E18Join_T
public import WitsBenchmark.SplitRows
public import WitsBenchmark.NeedNear

@[expose] public section

/-! Soundness of the panel tests `tabT`, `gate`, `cellsT`, `segD`, `rowsD` for Proposition E.18: the statements of the layers, one `Prop`
each. `PanPlan.layers` in `PanJoin_T` proves all of them. PanAssembly proves from these statements and the acceptance of all panels exactly the premises of the split theorems.

The conclusion of a panel is a bound for ALL phases `x₀ + h v`, `|v| ≤ 1` (structure `RowsOk`); there are no node goals. -/
set_option autoImplicit false
noncomputable section
namespace PanPlan
open Real Finset Polynomial
open Pan (Has Gd Pd Nd Cd Bk Cr Sd St Tb Sg)
open Wits.Gaussian.V14.Interpolation (node pin)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables (Family arcFamily wideFamily cutPos physicalEll)
open Wits.Gaussian.V14.Interpolation.Bernstein.Tables.Family (Charges extensionError centerRange)
open Wits.Gaussian.V13.FixedPath (ruleNode ruleCoeff)
open Wits.Gaussian.V13.Flow (gauss)

/-! ### What a panel is about -/
/-- digit `n` of a packed number of the test (bias `2^124`, unit `2^-104`) and the polynomial it stands for -/
def dig (G n : ℕ) : ℝ := (((G/2^(256*n)%2^256:ℕ):ℝ)-2^124)/2^104
def val (G : ℕ) (v : ℝ) : ℝ := ∑ n ∈ Finset.range 24, dig G n*v^n

/-- A family with affine phase `X v = x₀ + h v`, `|v| ≤ 1`, the integers of the test and the tolerances. -/
structure Desc (m : ℕ) where
  fam : ℝ → Family (m+1)
  x₀ : ℝ
  h : ℝ
  /-- `(fam x).shift = s (e + x)`, `e` is 0 or 1 -/
  s : ℝ
  e : ℕ
  rate : ℝ
  cuts : Fin (m+2) → List ℤ
  cells : Fin (m+1) → List (List ℤ)
  /-- the free cut -/
  k : Fin m
  /-- half-width of the strip and the tracked cells -/
  q : ℝ
  track : Fin (m+1) → Prop
  /-- tolerances: nodes, strips, jumps, free cut; `G` is the polynomial for the free cut -/
  eN : Fin (m+1) → ℝ
  eS : ℝ
  eJ : Fin m → ℝ
  eF : ℝ
  G : ℕ
  /-- residual tolerances of the receiver at both ends and in the middle, and the error they allow -/
  tE : ℕ
  tM : ℕ
  κ : ℝ
  /-- centres plus 8100 and binary exponents of the cells -/
  C : Fin (m+1) → ℕ
  sh : Fin (m+1) → ℕ

namespace Desc
variable {m : ℕ}
def X (D : Desc m) (v : ℝ) : ℝ := D.x₀+D.h*v
/-- the family at the panel variable `v` -/
def F (D : Desc m) (v : ℝ) : Family (m+1) := D.fam (D.X v)
/-- signal minus centre -/
def off (D : Desc m) (i : Fin (m+1)) (z v : ℝ) : ℝ := (D.F v).r i z-((D.C i:ℝ)-8100)/135
/-- the moment `n` of cell `i` in the scale of the test -/
def amp (D : Desc m) (i : Fin (m+1)) (n : ℕ) (v : ℝ) : ℝ :=
  2^(D.sh i)/2^16*(5*√(2*π))*∑ j, (D.F v).nodeMass i j*exp (-(D.off i (ruleNode j) v^2/2))*(4*D.off i (ruleNode j) v)^n
/-- centre and exponent as functions of a number -/
def c (D : Desc m) (n : ℕ) : ℕ := if h : n < m+1 then D.C ⟨n,h⟩ else 0
def ex (D : Desc m) (n : ℕ) : ℕ := if h : n < m+1 then D.sh ⟨n,h⟩ else 0
/-- segment `j` consists of the mesh points `K j ≤ k < K (j+1)`, `j ≤ m+1`; between two centres, or 1361 steps beyond the first and last one -/
def K (D : Desc m) (j : ℕ) : ℕ := if j = 0 then D.c 0-1361 else if j ≤ m+1 then D.c (j-1) else D.c m+1362
/-- error of a force or price of the test against the exact one with the receiver `grid` -/
def δ (D : Desc m) : ℝ := 55*1.6e-15+6e5*D.κ+1e-14

/-- Facts about the family; proved for the two families in PanAssembly from existing theorems. -/
structure Good (D : Desc m) : Prop where
  phase : ∀ x, (D.fam x).phase = x
  rate : ∀ x, (D.fam x).rate = D.rate
  shift : ∀ x, (D.fam x).shift = D.s*(D.e+x)
  cuts : ∀ x, (D.fam x).cuts = D.cuts
  cells : ∀ x, (D.fam x).cells = D.cells
  range : ∀ v, |v| ≤ 1 → |D.X v| ≤ 1.05
  half : 0 < D.h ∧ D.h ≤ 0.21
  small : 1 ≤ m ∧ m ≤ 12
  strip : 1 ≤ D.q ∧ D.q ≤ 1.15
  speed : 0 ≤ D.rate ∧ D.rate ≤ 6.25
  scale : 0 ≤ D.s ∧ D.s ≤ 1.65 ∧ D.e ≤ 1
  /-- the two admitted sets of residual tolerances -/
  tol : (D.tE ≤ 117 ∧ D.tM ≤ 120 ∧ D.κ = 2e-15) ∨ (D.tE ≤ 103 ∧ D.tM ≤ 110 ∧ D.κ = 8e-20)
  ok : ∀ x, |x| ≤ 1.05 → ∃ n E B, (D.fam x).ok n E B
  cloud : ∀ x, |x| ≤ 1.05 → Wits.Gaussian.V13.FixedPath.StripData
    (fun p : Fin (m+1) × Fin 48 => (D.fam x).nodeMass p.1 p.2) (fun p => (D.fam x).r p.1 (ruleNode p.2))
  center : ∀ x, |x| ≤ 1.05 → (D.fam x).centerRange
  total : ∀ x, |x| ≤ 1.05 → ∑ i, ∑ j, (D.fam x).nodeMass i j ≤ 1.01
  charges : ∀ x, |x| ≤ 1.05 → (D.fam x).Charges 1e-26
  extension : ∀ x, |x| ≤ 1.05 → (D.fam x).extensionError
end Desc

/-! ### Static data -/
/-- one node of the rule or of the strip: Chebyshev values, the two weights of the cuts, the quadrature weight -/
structure NodeOk (n : Nd) (z w : ℝ) : Prop where
  len : n.t.length = 11
  t : ∀ k < 11, |(n.t.getD k 0:ℝ)/2^104-Wits.Gaussian.V14.Outer.cheb k z| ≤ 2/2^104
  a : |(n.a:ℝ)/2^104-((1-z)/10+1/16)| ≤ 1/2^104
  b : |(n.b:ℝ)/2^104-((1+z)/10+1/16)| ≤ 1/2^104
  q : |(n.q:ℝ)/2^104-w| ≤ 1/2^104

/-- the data common to all panels of a family -/
structure Common (q : ℝ) (g : Gd) : Prop where
  nds : List.Forall₂ (fun n (j : Fin 48) => NodeOk n (ruleNode j) (ruleCoeff j)) g.nds (List.finRange 48)
  QN : g.QN = Pan.N0*(g.nds.map Nd.q).sum
  J : ∃ d : ℕ → ℕ, g.J = ∑ n ∈ Finset.range 24, d n*2^(256*n) ∧
    ∀ n < 24, |(d n:ℝ)/2^104-exp (-(1/36450))/(540^n*n.factorial)| ≤ 1/2^104
  q2 : |(g.q2:ℝ)/2^104-exp (-(2/36450))| ≤ 1/2^104
  f : |(g.kc.f:ℝ)/2^104-1/(128*135*√(2*π))| ≤ 1/2^104
  c : |(g.kc.c:ℝ)/2^104-1/(16*135*√(2*π))| ≤ 1/2^104
  sp : List.Forall₂ (fun n (k : ℕ) => NodeOk n (q*cos (node 24 k)) 0) g.sp (List.range 25)
  le : NodeOk g.le (-1) 0
  ri : NodeOk g.ri 1 0

/-- the data of segment `j`, as written by wr.py: two blocks, the exponent is the largest one of the cells in reach, the tolerance belongs to the
nearer cell; the exponent `e` of the state in front of the segment is not too small for the mass at the first point -/
structure SegFits {m : ℕ} (D : Desc m) (j : ℕ) (s : Sg) : Prop where
  num : s.j = j
  start : s.b.k0 = D.K j
  mid : s.b'.n = 0 ∨ s.b'.k0 = s.b.k0+s.b.n
  stop : s.b.k0+s.b.n+s.b'.n = D.K (j+1)
  ends : j = 0 ∨ j = m+1 → s.b'.n = 0
  half : 1 ≤ j → j ≤ m → 2*s.b.n ≤ D.c j-D.c (j-1) ∧ D.c j-D.c (j-1) ≤ 2*s.b.n+1
  top : ∀ l ≤ m, j ≤ l+2 → l ≤ j+1 → D.ex l ≤ s.b.hm ∧ D.ex l ≤ s.b'.hm
  cap : s.b.hm ≤ 48 ∧ s.b'.hm ≤ 48
  first : j = 0 → s.b.t0+D.ex 0 ≤ s.b.hm+D.tE
  last : j = m+1 → s.b.t0+D.ex m ≤ s.b.hm+D.tE
  inner : 1 ≤ j → j ≤ m → s.b.t0+D.ex (j-1) ≤ s.b.hm+D.tM ∧ s.b'.t0+D.ex j ≤ s.b'.hm+D.tM
  st : ∃ e qs bs, s.st = .ok e qs bs [] ∧ (if j = 0 then D.ex 0+112 else D.ex (j-1)+36) ≤ e
  rn : if j = 0 then 1361 ≤ s.rn else s.rn = 0
  rf : if j ≤ 1 then 1361 ≤ s.rf else s.rf+1 = D.c (j-1)-D.c (j-2)
  ln : if j ≤ m then s.ln = 0 else 1361 ≤ s.ln
  lf : if j+1 ≤ m then s.lf = D.c (j+1)-D.c j else 1361 ≤ s.lf

/-- the data of a panel belong to `D` -/
structure Fits {m : ℕ} (D : Desc m) (g : Gd) (p : Pd) : Prop where
  common : Common D.q g
  x : ∃ a h : ℤ, (p.x:ℤ) = Pan.N0+a+h*2^256 ∧ |(a:ℝ)/2^104-D.x₀| ≤ 1/2^104 ∧ |(h:ℝ)/2^104-D.h| ≤ 1/2^104
  x1 : p.x1 = p.x+D.e*2^104
  pin : |(p.pin:ℝ)/2^104-D.s| ≤ 1/2^104
  cuts : p.cuts = List.ofFn D.cuts
  cells : p.cells = List.ofFn D.cells
  widths : (∀ i, (D.cuts i).length ≤ 21) ∧ ∀ i, 1 ≤ (D.cells i).length ∧ (D.cells i).length ≤ 11 ∧ ∀ l ∈ D.cells i, l.length ≤ 21
  cd : List.Forall₂ (fun (c : Cd) i => c.c = D.C i ∧ c.sh = D.sh i ∧ |(c.L:ℝ)/2^209-D.sh i*Real.log 2| ≤ 1/2^209) p.cd (List.finRange (m+1))
  left : 2000 ≤ D.c 0
  right : D.c m ≤ 14200
  gaps : ∀ j < m, D.c j+850 ≤ D.c (j+1) ∧ D.c (j+1) ≤ D.c j+1200
  exponents : ∀ i, D.sh i ≤ 48
  steps : ∀ j < m, D.ex j ≤ D.ex (j+1)+20 ∧ D.ex (j+1) ≤ D.ex j+20
  cr : List.Forall₂ (fun (r : Cr) (i : Fin (m+1)) => r.c = D.C i ∧ (r.eN:ℝ)/2^104 ≤ D.eN i ∧
    (D.track i → r.st = true ∧ (r.eS:ℝ)/2^104 ≤ D.eS) ∧
    ∀ k : Fin m, i = k.succ → (r.eJ:ℝ)/2^104 ≤ D.eJ k ∧ (r.eJ = 0 ↔ k = D.k)) p.cr (List.finRange (m+1))
  fi : p.fi = D.k.val+1
  free : p.free = D.cuts D.k.castSucc.succ
  kr : |(p.kr:ℝ)/2^104-D.rate/5/√(2*π)| ≤ 1/2^104
  eF : (p.eF:ℝ)/2^104 ≤ D.eF
  G : D.G < 2^6144 ∧ ∀ n < 24, |dig D.G n| ≤ 1e-6

/-! ### Lane B, first part: the Gaussian table -/
/-- row `l ≤ 1600`: the digit `n < 24` is `exp (-l²/36450) (l/540)^n/n!`; the error has a part relative to the row and an absolute part -/
def TableOk (rows : List ℕ) : Prop :=
  rows.length = 1601 ∧ ∀ l ≤ 1600, ∃ d : ℕ → ℕ, rows.getD l 0 = ∑ n ∈ Finset.range 24, d n*2^(256*n) ∧ (∀ n, d n ≤ 2^105) ∧
    ∑ n ∈ Finset.range 24, |(d n:ℝ)/2^104-exp (-((l:ℝ)^2/36450))*((l:ℝ)/540)^n/n.factorial| ≤
      1e-23*exp (-((l:ℝ)^2/36450)+(l:ℝ)/540)+3e-28
/-- digit `n` of the row `l` -/
def tdig (rows : List ℕ) (l n : ℕ) : ℕ := rows.getD l 0/2^(256*n)%2^256
/-- the literals of the table columns: digit `n` of row `l` in slot `l`, and in slot `1600-l` -/
def ColsOk (rows Hs Hr : List ℕ) : Prop :=
  Hs.length = 20 ∧ Hr.length = 20 ∧ ∀ n < 20, Hs.getD n 0 = ∑ l ∈ Finset.range 1601, tdig rows l n*2^(256*l) ∧
    Hr.getD n 0 = ∑ l ∈ Finset.range 1601, tdig rows (1600-l) n*2^(256*l)
/-- **Layer 1** -/
def TableLayer : Prop := ∀ (q : ℝ) (g : Gd) (Hs Hr : List ℕ), Common q g → Pan.tabT g Hs Hr = true →
  ∃ rows, TableOk rows ∧ ColsOk rows Hs Hr ∧ ∀ {β : Type} (z : β) (k : List ℕ → β), Pan.rowsG z g k = k rows

/-! ### Lane A: coefficients, cells and moments -/
/-- allowed absolute error of the moment `n` -/
def momErr (n : ℕ) : ℝ := if n ≤ 8 then (7*n+4)/2^80 else (n-8)/2^61

/-- The common front part of `cellsT` and `rowsD`: Chebyshev values at the phase, shift, cuts, coefficients of the trial.
The first five fields say that the tests of this part have passed and what is handed over, for every continuation. -/
structure Front {m : ℕ} (D : Desc m) (p : Pd) (shift : ℕ) (Ts ps Ds : List ℕ) (V : Fin (m+1) → List ℕ) : Prop where
  goT : ∀ {β : Type} (z : β) (k : List ℕ → β), Pan.chebs z p.x k = k Ts
  goS : ∀ {β : Type} (z : β) (k : ℕ → β), Pan.mc z p.pin p.x1 k = k shift
  goP : ∀ {β : Type} (z : β) (k : List ℕ → β), Pan.fL z (Pan.combs Ts p.cuts) k = k ps
  goD : ∀ {β : Type} (z : β) (k : List ℕ → β),
    Pan.fL z (Pan.N0::Pan.one::Pan.ders p.x Ts.tail Pan.one Pan.N0 []) k = k Ds
  goV : ∀ i (k : List ℕ → Bool), Pan.vals Ts shift (D.C i) (D.cells i) k = k (V i)
  move : Has shift (fun v => (D.F v).shift) (1/2^72)
  chebs : Ts.length = 21 ∧ ∀ n < 21, Has (Ts.getD n 0) (fun v => Wits.Gaussian.V14.Outer.cheb n (D.X v)) (1/2^72)
  ders : ∀ n < 21, Has (Ds.getD n 0) (fun v => deriv (Wits.Gaussian.V14.Outer.cheb n) (D.X v)) (1/2^50)
  cut : ps.length = m+2 ∧ ∀ i : Fin (m+2), Has (ps.getD i.val 0) (fun v => cutPos (D.X v) (D.cuts i)) (1/2^70)
  /-- the form in which the nodes, the strip points and the two ends are used -/
  site : ∀ (i : Fin (m+1)) (n : Nd) (z w : ℝ), |z| ≤ 1.15 → NodeOk n z w → ∀ {β : Type} (bad : β) (k : ℕ → ℕ → β),
    Pan.site bad (V i) (ps.getD i.val 0) (ps.getD (i.val+1) 0) n k = bad ∨
    ∃ s X, Pan.site bad (V i) (ps.getD i.val 0) (ps.getD (i.val+1) 0) n k = k s X ∧ Has s (D.off i z) (1/2^66) ∧
      Has X (fun v => (D.F v).input i z/5) (1/2^66)

/-- the literal lists are the moments of the cells -/
def Mom {m : ℕ} (D : Desc m) (As : List (List ℕ)) : Prop :=
  As.length = m+1 ∧ ∀ i : Fin (m+1), (As.getD i.val []).length = 21 ∧
    ∀ n ≤ 20, Has ((As.getD i.val []).getD n 0) (D.amp i n) (momErr n)

/-- the cell is the first or the last one -/
def End {m : ℕ} (i : Fin (m+1)) : Prop := i.val = 0 ∨ i.val = m
/-- what the size part of `gate` gives -/
structure Sizes {m : ℕ} (D : Desc m) : Prop where
  off : ∀ (i : Fin (m+1)) (z v : ℝ), |z| ≤ 1.15 → |v| ≤ 1 → |D.off i z v| ≤ 0.2701 ∧ (¬End i → |D.off i z v| ≤ 0.2001)
  mass : ∀ (i : Fin (m+1)) (v : ℝ), |v| ≤ 1 → 0.187/2^16 ≤ D.amp i 0 v ∧ D.amp i 0 v ≤ 8.001/2^16
  tail : ∀ (i : Fin (m+1)) (v : ℝ), |v| ≤ 1 → D.amp i 20 v ≤ 1.001/24*D.amp i 0 v ∧ (¬End i → D.amp i 20 v ≤ 1.001/2^12*D.amp i 0 v)
/-- **Layer 2** -/
def CellLayer : Prop := ∀ {m : ℕ} (D : Desc m) (g : Gd) (p : Pd) (As : List (List ℕ)), D.Good → Fits D g p →
  Pan.gate p As = true → Pan.cellsT g p As = true → (∃ shift Ts ps Ds V, Front D p shift Ts ps Ds V) ∧ Mom D As ∧ Sizes D

/-! ### Lane B, second part: packed sums on the mesh -/
/-- the real mesh point of the number `k` -/
def mesh (k : ℕ) : ℝ := ((k:ℝ)-8100)/135
/-- slot `l` (6144 bits) of a packed number -/
def slot (x l : ℕ) : ℕ := x/2^(6144*l)%2^6144
/-- a number holds the polynomial `p` with digits of 256 bits and bias `2^255` -/
def Wide (x : ℕ) (p : ℤ[X]) : Prop :=
  (∀ k, 24 ≤ k → p.coeff k = 0) ∧ (∀ k, |p.coeff k| ≤ 2^254) ∧ (x:ℤ) = ∑ k ∈ Finset.range 24, (p.coeff k+2^255)*2^(256*k)
/-- mass at `y` in the scale of a block with exponent `hm` -/
def massAt {m : ℕ} (D : Desc m) (hm : ℕ) (y v : ℝ) : ℝ := 2^hm/2^16*(10*π)*(D.F v).gridTotal y

/-- binary logarithm of the number of slots of a segment -/
def dep (m j : ℕ) : ℕ := if j = 0 ∨ j = m+1 then 11 else 10
/-- The two numbers of a block with `2^d` slots (`a`: mass, `b`: mass and first moment). Mass and first moment are not claimed separately with a
strong bound; what counts is the receiver `N/(540 T)-60`. -/
def Sums {m : ℕ} (D : Desc m) (d k0 n hm a b : ℕ) : Prop :=
  n ≤ 2^d ∧ a < 2^(6144*2^d) ∧ b < 2^(6144*2^d) ∧ ∀ j < n, ∃ T N : ℤ[X], Wide (slot a j) T ∧ Wide (slot b j) N ∧ ∀ v : ℝ, |v| ≤ 1 →
    |aeval v T/2^208-massAt D hm (mesh (k0+j)) v| ≤ 1e-3*massAt D hm (mesh (k0+j)) v ∧
    ∀ (i : Fin (m+1)) (z : ℝ), |z| ≤ 1.15 →
      gauss (mesh (k0+j)-(D.F v).r i z)*|aeval v N/2^208/540-(60+(D.F v).grid (mesh (k0+j)))*(aeval v T/2^208)| ≤
        1.5e-15*exp (-|mesh (k0+j)-(D.F v).r i z|)*massAt D hm (mesh (k0+j)) v

/-- **Additional facts on the data of a panel** (they hold for all 15 panels and are tested by `Pan.tame`): larger gaps, end cells lighter than their
neighbours, smaller steps of the exponents inside -/
structure Tame {m : ℕ} (D : Desc m) : Prop where
  two : 2 ≤ m ∧ m ≤ 12
  low : 2000 ≤ D.c 0
  gap : ∀ j < m, D.c j+880 ≤ D.c (j+1) ∧ D.c (j+1) ≤ D.c j+1200
  first : D.c 0+1100 ≤ D.c 1
  last : D.c (m-1)+1100 ≤ D.c m
  span : D.c 0+2110 ≤ D.c 2
  span' : D.c (m-2)+2110 ≤ D.c m
  step : ∀ j < m, D.ex j ≤ D.ex (j+1)+20 ∧ D.ex (j+1) ≤ D.ex j+20
  inner : ∀ j, 1 ≤ j → j+1 < m → D.ex j ≤ D.ex (j+1)+12 ∧ D.ex (j+1) ≤ D.ex j+12
  firstE : D.ex 1 ≤ D.ex 0
  lastE : D.ex (m-1) ≤ D.ex m
  exl : ∀ i, D.sh i ≤ 48

/-- the digits of the moments are small and the exponents of the blocks are at most 40 above those of the cells in reach -/
def SmallD (m : ℕ) (As : List (List ℕ)) : Prop := ∀ i < m+1, ∀ n < 21, ∀ k < 24, |(((As.getD i []).getD n 0/2^(256*k)%2^256:ℕ):ℤ)-2^124| ≤ 2^92
def Reach {m : ℕ} (D : Desc m) (j : ℕ) (s : Sg) : Prop := ∀ l ≤ m, j ≤ l+2 → l ≤ j+1 → s.b.hm ≤ D.ex l+40 ∧ s.b'.hm ≤ D.ex l+40
/-- **Layer 3**: the digits of the cells `j-2 .. j+1` are handed over, and each of the two blocks is a walk over the right sums -/
def SumLayer : Prop := ∀ {m : ℕ} (D : Desc m) (g : Gd) (p : Pd) (As : List (List ℕ)) (rows Hs Hr : List ℕ) (j : ℕ) (s : Sg), D.Good →
  Fits D g p → TableOk rows → ColsOk rows Hs Hr → Mom D As → Sizes D → Tame D → SmallD m As → j ≤ m+1 → SegFits D j s → Reach D j s →
  ∃ (c₁ s₁ c₂ s₂ c₃ s₃ c₄ s₄ : ℕ) (P Q R S : List Pan.K4), (∀ k, Pan.cellD true Hs p.cd As j k = k c₁ s₁ P) ∧
    (∀ k, Pan.cellD true Hs p.cd As (Nat.succ j) k = k c₂ s₂ Q) ∧ (∀ k, Pan.cellD false Hr p.cd As (Nat.succ (Nat.succ j)) k = k c₃ s₃ R) ∧
    (∀ k, Pan.cellD false Hr p.cd As (Nat.succ (Nat.succ (Nat.succ j))) k = k c₄ s₄ S) ∧
    ∀ x ∈ [s.b,s.b'], ∃ a b, Sums D (dep m j) x.k0 x.n x.hm a b ∧ ∀ st, Pan.blockD (dep m j) x c₁ s₁ P c₂ s₂ Q c₃ s₃ R c₄ s₄ S st =
      Pan.walk x.hm x.t0 (dep m j) x.n (Nat.shiftLeft 6144 (dep m j)) a b 0 0 st

/-! ### Lane C: the receiver -/
/-- The list of the solver for the segment `j`, last mesh point first: `540 (b+60)` and its square over `2^16`, where `b` is the receiver up to
an error that is small after weighting with the density of any signal. -/
structure OutOk {m : ℕ} (D : Desc m) (j : ℕ) (out : List (ℕ × ℕ)) (b : ℕ → ℝ → ℝ) : Prop where
  len : out.length = D.K (j+1)-D.K j
  first : ∀ n < out.length, Has (out.getD n (0,0)).1 (fun v => 540*(b (D.K (j+1)-1-n) v+60)) 0
  second : ∀ n < out.length, Has (out.getD n (0,0)).2 (fun v => (540*(b (D.K (j+1)-1-n) v+60))^2/2^16) 6e-15
  range : ∀ k v, |v| ≤ 1 → D.K j ≤ k → k < D.K (j+1) → |b k v| ≤ 64
  close : ∀ k v, |v| ≤ 1 → D.K j ≤ k → k < D.K (j+1) → |(D.F v).grid (mesh k)-mesh k| ≤ 12
  near : ∀ k v, |v| ≤ 1 → D.K j ≤ k → k < D.K (j+1) → ∀ (i : Fin (m+1)) (z : ℝ), |z| ≤ 1.15 →
    gauss (mesh k-(D.F v).r i z)*|b k v-(D.F v).grid (mesh k)| ≤ 1.6e-15*exp (-|mesh k-(D.F v).r i z|)+D.κ
/-- **Layer 4** -/
def SolveLayer : Prop := ∀ {m : ℕ} (D : Desc m) (g : Gd) (p : Pd) (j : ℕ) (s : Sg) (a b a' b' e qs bs : ℕ) (out : List (ℕ × ℕ)),
  D.Good → Fits D g p → Sizes D → j ≤ m+1 → SegFits D j s → Sums D (dep m j) s.b.k0 s.b.n s.b.hm a b →
  Sums D (dep m j) s.b'.k0 s.b'.n s.b'.hm a' b' →
  Pan.stF (Pan.walk s.b.hm s.b.t0 (dep m j) s.b.n (Nat.shiftLeft 6144 (dep m j)) a b 0 0 s.st) (fun st =>
    Pan.walk s.b'.hm s.b'.t0 (dep m j) s.b'.n (Nat.shiftLeft 6144 (dep m j)) a' b' 0 0 st) = .ok e qs bs out → ∃ b, OutOk D j out b

/-! ### Lane D: rows, forces and prices -/
/-- the numbers of segment `j` are the partial sums of a good receiver -/
def SegOk {m : ℕ} (D : Desc m) (rows : List ℕ) (j : ℕ) (S : List (List ℕ)) : Prop :=
  ∃ (rn rf ln lf : ℕ) (out : List (ℕ × ℕ)) (b : ℕ → ℝ → ℝ), OutOk D j out b ∧ S = Pan.segR (Pan.rowsM rows) rn rf ln lf out ∧
    (if j = 0 then 1361 ≤ rn else rn = 0) ∧ (if j ≤ 1 then 1361 ≤ rf else rf+1 = D.c (j-1)-D.c (j-2)) ∧
    (if j ≤ m then ln = 0 else 1361 ≤ ln) ∧ (if j+1 ≤ m then lf = D.c (j+1)-D.c j else 1361 ≤ lf)
/-- the conclusion of a panel, for all its phases -/
structure RowsOk {m : ℕ} (D : Desc m) : Prop where
  nodes : ∀ v, |v| ≤ 1 → ∀ i j, |(D.F v).pointG (D.F v).grid i (ruleNode j)| ≤ D.eN i+D.δ
  strip : ∀ v, |v| ≤ 1 → ∀ i, D.track i → ∀ k : ℕ, k ≤ 24 → |(D.F v).pointG (D.F v).grid i (D.q*cos (node 24 k))| ≤ D.eS+D.δ
  jump : ∀ v, |v| ≤ 1 → ∀ i, i ≠ D.k → |(D.F v).jump (D.F v).grid i| ≤ D.eJ i+2*D.δ
  free : ∀ v, |v| ≤ 1 → |(D.F v).edgeTerm false (D.F v).grid D.k-val D.G v| ≤ D.eF+D.δ/3
/-- **the free cut is straight**: only two coefficients, the usual size, and it is not centred at the phase; true for all 15 panels -/
def Desc.Straight {m : ℕ} (D : Desc m) : Prop := ∃ (c₀ c₁ : ℤ) (l : List ℤ), D.cuts D.k.castSucc.succ = c₀::c₁::l ∧ (∀ c ∈ l, c = 0) ∧ |c₀| ≤ 8*Pan.SC ∧
  (Pan.SC:ℤ) ≤ 10*c₁ ∧ c₁ ≤ 2*Pan.SC ∧ 1/100 ≤ D.h ∧ 0.1 ≤ (c₀:ℝ)/Pan.SC+(c₁:ℝ)/Pan.SC*D.x₀
/-- **Layer 5** -/
def RowLayer : Prop := ∀ {m : ℕ} (D : Desc m) (g : Gd) (p : Pd) (rows : List ℕ) (Ss : List (List (List ℕ))) (shift : ℕ) (Ts ps Ds : List ℕ)
  (V : Fin (m+1) → List ℕ), D.Straight → D.Good → Fits D g p → TableOk rows → (∀ {β : Type} (z : β) (k : List ℕ → β), Pan.rowsG z g k = k rows) →
  Front D p shift Ts ps Ds V → Sizes D → Ss.length = m+2 → (∀ j ≤ m+1, SegOk D rows j (Ss.getD j [])) →
  Pan.rowsD g p D.G Ss = true → RowsOk D

/-! ### Lanes D (force) and E: from the rows to the conclusions -/
/-- bounds for the weights of the force: `2 ∑ mass |velocity|` for every cell, density times velocity for every cut -/
def WeightAt {m : ℕ} (g : Family (m+1)) (W : Fin (m+1) → ℝ) (U : Fin m → ℝ) : Prop :=
  (∀ i, ∑ j, g.nodeMass i j*(2*|physicalEll g.phase g.rate (ruleNode j) (g.cuts i.castSucc) (g.cuts i.succ) (g.cells i)|) ≤ W i) ∧
  ∀ i, g.cutWeight i*|g.cutSpeed i| ≤ U i
/-- **Layer 6**: the force for every phase of a panel -/
def ForceLayer : Prop := ∀ {m : ℕ} (D : Desc m) (v : ℝ) (W : Fin (m+1) → ℝ) (U : Fin m → ℝ), D.Good → RowsOk D → |v| ≤ 1 → WeightAt (D.F v) W U →
  |(D.F v).continuousForce-val D.G v| ≤ ∑ i, W i*(D.eN i+D.δ)+∑ i, (if i = D.k then 0 else U i*(D.eJ i+2*D.δ))+(D.eF+D.δ/3)+1e-31

def Wa : Fin 12 → ℝ := ![1e-5,1e-5,9e-4,0.048,0.46,0.94,0.472,0.051,1e-3,1e-5,1e-5,1e-5]
def Ua : Fin 11 → ℝ := ![1e-5,1e-5,3.5e-4,0.0117,0.0651,0.067,0.0122,3.5e-4,1e-5,1e-5,1e-5]
def Ww : Fin 13 → ℝ := ![1e-5,1e-5,1e-5,9e-4,0.048,0.46,0.94,0.46,0.048,9e-4,1e-5,1e-5,1e-5]
def Uw : Fin 12 → ℝ := ![1e-5,1e-5,1e-5,3.5e-4,0.0117,0.0651,0.0651,0.0117,3.5e-4,1e-5,1e-5,1e-5]
/-- **Layer 7**: crude weights everywhere, good ones for the late panels -/
structure WeightLayer : Prop where
  all : ∀ x : ℝ, |x| ≤ 1.05 → ∃ W U, WeightAt (arcFamily x) W U ∧ (∀ i, 0 ≤ W i) ∧ (∀ i, 0 ≤ U i) ∧ ∑ i, W i ≤ 3.4 ∧ ∑ i, U i ≤ 1.5
  late : ∀ x ∈ Set.Icc (0.879:ℝ) 1.05, WeightAt (arcFamily x) Wa Ua
  wide : ∀ x : ℝ, |x| ≤ 0.2 → WeightAt (wideFamily x) Ww Uw

/-- **Layer 8**: second derivatives from bounds of the force on one interval of phases, by interpolation in nodes that may be placed anywhere
inside the panel. `val G` is the measured force; its derivative is compared with the one of the comparison force separately. -/
structure CurveLayer : Prop where
  /-- panel d12 -/
  first : ∀ G : ℕ, (∀ n < 24, |dig G n| ≤ 1e-6) →
    (∀ v, |v| ≤ 1 → |(arcFamily (239/250+153/2000*v)).continuousForce-val G v| ≤ 1.6e-12) →
    (∀ v, |v| ≤ 1 → |deriv (val G) v/(153/2000)*(2/pin)+2.24e-7*cos (π/2*(1+(239/250+153/2000*v)))*(π/pin)| ≤ 1e-9) →
    ∀ t ∈ Set.Icc Wits.Gaussian.V14.Split.cut Wits.Gaussian.V14.Outer.Debit.phase,
      Wits.Gaussian.V14.PhasePrices.Test Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.arcCost t 1.7e-8
  /-- panel q13 -/
  next : ∀ G : ℕ, (∀ n < 24, |dig G n| ≤ 1e-6) →
    (∀ v, |v| ≤ 1 → |(arcFamily (39/40+187/2500*v)).continuousForce-val G v| ≤ 3.1e-12) →
    (∀ v, |v| ≤ 1 → |deriv (val G) v/(187/2500)*(2/pin)+2.24e-7*cos (π/2*(1+(39/40+187/2500*v)))*(π/pin)| ≤ 1e-9) →
    ∀ t ∈ Set.Icc Wits.Gaussian.V14.Outer.Debit.phase 3.348,
      Wits.Gaussian.V14.PhasePrices.Test Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.arcCost t 2.8e-8
  /-- the wide panel -/
  wide : ∀ G : ℕ, (∀ n < 24, |dig G n| ≤ 1e-6) →
    (∀ v, |v| ≤ 1 → |(wideFamily (0+1/5*v)).continuousForce-val G v| ≤ 6e-13) →
    (∀ v, |v| ≤ 1 → |deriv (val G) v/(1/5)/0.16-2.1275e-7| ≤ 2e-10) →
    ∀ t, |t-Wits.Gaussian.V14.Outer.Debit.phase| ≤ 0.021 → DifferentiableAt ℝ Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.wideCost t ∧
      DifferentiableAt ℝ (deriv Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.wideCost) t ∧
      |deriv (deriv Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.wideCost) t-2.1275e-7| ≤ 9e-9

/-- bounds at one phase: nodes, jumps, strip points -/
structure Small {m : ℕ} (g : Family (m+1)) (k : Fin m) (track : Fin (m+1) → Prop) (q e J S : ℝ) : Prop where
  nodes : ∀ i j, |g.pointG g.grid i (ruleNode j)| ≤ e
  jump : ∀ i, i ≠ k → |g.jump g.grid i| ≤ J
  strip : ∀ i, track i → ∀ l : ℕ, l ≤ 24 → |g.pointG g.grid i (q*cos (node 24 l))| ≤ S

section
open Wits.Gaussian.V14 Wits.Gaussian.V14.Outer.Debit Wits.Gaussian.V14.Outer.Debit.Moving Wits.Gaussian.V14.Outer.Debit.Moving.Trial
open Wits.Gaussian.V14.Interpolation.Extension (arcX wideX)
open Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
/-- **Layer 9**: squared score, sum of squared jumps, slope on the enlarged cells -/
structure ScoreLayer : Prop where
  arc : ∀ t ∈ Set.Icc (0:ℝ) (pin+0.07), ∀ e J S : ℝ, 0 ≤ e → 0 ≤ J → 0 ≤ S →
    Small (arcFamily (arcX t)) 5 (fun i => i ≠ 0 ∧ i ≠ 11) 1.14 e J S → Split.Rows t (1.01*e+1e-12) (J+1e-12) (3.1*S+1e-12)
  wide : ∀ t, |t-Outer.Debit.phase| ≤ 0.032 → ∀ e J S : ℝ, 0 ≤ e → 0 ≤ J → 0 ≤ S → 3.1*S+1e-12 ≤ 5e-11 →
    Small (wideFamily (wideX t)) 6 (fun _ => True) 1.15 e J S →
    StaticChecks Wits.Gaussian.Reference.classical 49.4 (Moving.Trial.wide t) Outer.Wide13.cells (Outer.Wide13.argument t) longSel (wideCuts t)
      (1.01*e+1e-12) (J+1e-12)
end
end PanPlan
end
