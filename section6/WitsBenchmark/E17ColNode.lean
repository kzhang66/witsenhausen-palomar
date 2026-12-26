/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17ColRow
public import WitsBenchmark.E17ColLit_M

@[expose] public section

/-! E.17, force columns: the kernel test of one block of gaps (definitions). -/
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
set_option maxHeartbeats 1000000
set_option autoImplicit false

def M336 : ℕ := 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444735
def M288 : ℕ := 497323236409786642155382248146820840100456150797347717440463976893159497012533375533055

/-- The ordinates of a block with their atoms and packed coefficients. -/
inductive Cells
  | nil
  | cons (p q K₁ K₀ : ℕ) (t : Cells)

def rowF (R : ℕ) (G : ℤ) (n : ℕ) : ℤ → Cells → (Cells → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℤ → Cells → (Cells → Bool) → Bool) (fun _ l k => k l)
    (fun _ ih Z l k =>
      seqZ (za G (zm (Int.negSucc 19) Z)) fun S => seqN (zn Z) fun z => seqN (zn S) fun s =>
      seqN (capE z) fun A => seqN (capE (Nat.succ (Nat.div (Nat.add s R) 20))) fun B =>
      seqN (f56 A 0) fun a₀ => seqN (f56 A 1) fun a₁ => seqN (f56 A 2) fun a₂ => seqN (f56 A 3) fun a₃ =>
      seqN (f56 B 0) fun b₀ => seqN (f56 B 1) fun b₁ => seqN (f56 B 2) fun b₂ => seqN (f56 B 3) fun b₃ =>
      cellF R G Z S a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ fun K₁ K₀ =>
      seqN (gau (Nat.mul 20 z)) fun p => seqN (gau s) fun q =>
      seqZ (za Z (Int.ofNat 1)) fun Z' => ih Z' (Cells.cons p q K₁ K₀ l) k) n

/-- All ordinates at one node. -/
def foldF (e : ℕ) (l : Cells) : ℕ → (ℕ → Bool) → Bool :=
  Cells.rec (motive := fun _ => ℕ → (ℕ → Bool) → Bool) (fun acc k => k acc)
    (fun p q K₁ K₀ _ ih acc k =>
      seqN (Nat.succ (Nat.shiftRight (Nat.mul e p) 128)) fun a => seqN (Nat.add a q) fun d =>
      seqN (Nat.div (Nat.mul a q) d) fun h =>
      seqN (Nat.add acc (Nat.add (Nat.mul K₁ (Nat.div (Nat.mul h a) d)) (Nat.mul K₀ (Nat.div (Nat.mul h q) d))))
        fun acc => ih acc k) l

def digF (A i : ℕ) : ℕ := Nat.land (Nat.shiftRight A (Nat.mul 288 i)) M288
/-- `x ≤ y` for integers. -/
def zle (x y : ℤ) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun m => Int.rec (motive := fun _ => Bool) (fun n => Nat.ble m n) (fun _ => false) y)
    (fun m => Int.rec (motive := fun _ => Bool) (fun _ => true) (fun n => Nat.ble n m) y) x
/-- `min x 0` and `max x 0`. -/
def zmin (x : ℤ) : ℤ := Int.rec (motive := fun _ => ℤ) (fun _ => Int.ofNat 0) (fun m => Int.negSucc m) x
def zmax (x : ℤ) : ℤ := Int.rec (motive := fun _ => ℤ) (fun m => Int.ofNat m) (fun _ => Int.ofNat 0) x
/-- `x - n`. -/
def zsub (x : ℤ) (n : ℕ) : ℤ := za x (Int.negOfNat n)

/-- `c`, scaled by `d`, is below (above) `v` times both ends of the front factor. -/
def under (u₁ u₂ d : ℕ) (c v : ℤ) : Bool :=
  seqZ v fun v => seqZ (zm c (Int.ofNat d)) fun c =>
  cond (zle c (zm (Int.ofNat u₁) v)) (zle c (zm (Int.ofNat u₂) v)) false
def above (u₁ u₂ d : ℕ) (c v : ℤ) : Bool :=
  seqZ v fun v => seqZ (zm c (Int.ofNat d)) fun c =>
  cond (zle (zm (Int.ofNat u₁) v) c) (zle (zm (Int.ofNat u₂) v) c) false

/-- Claimed field `j` of 48 bits with bias `2^47`. -/
def claim (V j : ℕ) : ℤ := zd (Nat.land (Nat.shiftRight V (Nat.mul 48 j)) 281474976710655) 140737488355328
/-- Bound `2^183` of the rounding of the weights in a sum. -/
def EPS : ℕ := 12259964326927110866866776217202473468949912977468817408
/-- Denominators: error slots, static part, left part, right part, each with the front scale `2^188`. -/
def dK : ℕ := 7770675568902916283842398083026196230785124274464293135505523225518975127155694895104
def dP : ℕ := 388533778445145814192119904151309811539256213723214656775276161275948756357784744755200000000
def dA : ℕ := 15277769822508645647336862023076143885422017133538757447854699103228346617998268619366072320000000000000000000
def dB : ℕ := 745984854614679963248870215970514838155371930348572141008530229649821612206946709929984000000000000000000000000

/-- One side: `x₀..x₃` the four sums, `c` the scale of the error `E`. -/
def sideOK (u₁ u₂ d c E V j : ℕ) (x₀ x₁ x₂ x₃ : ℤ) : Bool :=
  seqN (Nat.add (Nat.mul (Nat.add (Nat.add (Nat.mul 80 (Nat.add (zn x₁) EPS)) (zn x₃)) EPS) T70) (Nat.mul c E)) fun w =>
  cond (under u₁ u₂ d (claim V j) (zsub (zm (za (zm (Int.ofNat 480) (zsub x₀ EPS))
      (zmin (zm (Int.ofNat 10) (zsub x₂ EPS)))) (Int.ofNat T70)) w))
    (above u₁ u₂ d (claim V (Nat.succ j)) (za (zm (za (zm (Int.ofNat 480) (za x₀ (Int.ofNat EPS)))
      (zmax (zm (Int.ofNat 10) (za x₂ (Int.ofNat EPS))))) (Int.ofNat T70)) (Int.ofNat w))) false

/-- The seven claims `V` of one node against the sums `D`. -/
def finF (T u₁ u₂ V D : ℕ) : Bool :=
  seqN (digF D 5) fun B => seqN (Nat.add EPS T) fun T =>
  seqN (Nat.mul 50000000 (Nat.add (Nat.sub (digF D 10) B) T)) fun e =>
  seqZ (zd (digF D 1) B) fun x =>
  cond (under u₁ u₂ dP (claim V 0) (zsub (zm (Int.ofNat 16777216) (zsub x EPS)) e))
    (cond (above u₁ u₂ dP (claim V 1) (za (zm (Int.ofNat 16777216) (za x (Int.ofNat EPS))) (Int.ofNat e)))
      (cond (above u₁ u₂ dK (claim V 6) (Int.ofNat (Nat.add (Nat.sub (digF D 13) B) T)))
        (cond (sideOK u₁ u₂ dA 1966080000000000000000000
            (Nat.add (Nat.sub (digF D 11) B) T) V 2 (zd (digF D 2) B) (zd (digF D 3) B) (zd (digF D 4) B) (zd (digF D 0) B))
          (sideOK u₁ u₂ dB 96000000000000000000000000
            (Nat.add (Nat.sub (digF D 12) B) T) V 4 (zd (digF D 6) B) (zd (digF D 7) B) (zd (digF D 8) B) (zd (digF D 9) B))
          false) false) false) false

/-- The claims `V` (336 bits each) of the nodes `n₀..n₀+k-1`. -/
def nodesF (l : Cells) (n₀ V k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i r =>
    cond (seqN (nodE (Nat.add n₀ i)) fun N => seqN (Nat.land N M160) fun e =>
      seqN (Nat.mul 2097152000 (Nat.land (Nat.shiftRight N 160) M64)) fun u₁ =>
      seqN (Nat.mul 2097152000 (Nat.land (Nat.shiftRight N 224) M64)) fun u₂ =>
      seqN (Nat.shiftLeft (Nat.mul (Nat.add (Nat.shiftRight (Nat.mul e 18) 128) 7702) T70) 112) fun T =>
      seqN (Nat.land (Nat.shiftRight V (Nat.mul 336 i)) M336) fun v =>
      foldF e l 0 (finF T u₁ u₂ v)) r false) k

/-- The ordinates `lo..lo+m-1` are inside the tables and nothing outside them matters. -/
def rangeF (R G : ℕ) (lo : ℤ) (m n₀ k : ℕ) : Bool :=
  decide (R ≤ 16 ∧ m ≤ 1151 ∧ n₀+k ≤ 180 ∧ -575 ≤ lo ∧ lo+m ≤ 576 ∧
    (G:ℤ)-20*lo+R ≤ 11900 ∧ 20*(lo+m)-G+R ≤ 11900 ∧
    (lo ≤ -574 ∨ 10980+(R:ℤ) ≤ G-20*(lo-1)) ∧ (575 ≤ lo+m ∨ 10980+(R:ℤ) ≤ 20*(lo+m)-G))

/-- The whole test of the gaps `|1000 g-G| ≤ R` with the ordinates `lo..lo+m-1`. -/
def pieceF (R G : ℕ) (lo : ℤ) (m n₀ V k : ℕ) : Bool :=
  cond (rangeF R G lo m n₀ k) (rowF R (Int.ofNat G) m lo Cells.nil fun l => nodesF l n₀ V k) false
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Col
