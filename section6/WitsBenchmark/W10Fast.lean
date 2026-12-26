/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W19FastX
public import WitsBenchmark.W19FastA_M
public import WitsBenchmark.E19AccV_T

@[expose] public section

/-! **Products of packs with stored constants and forced intermediate values.** Same numbers as `Shape.mul`, `Shape.tidy`;
only the work of the kernel is smaller. -/
namespace W10
open W19
set_option autoImplicit false
set_option maxRecDepth 4000

/-- The constants of a shape that a product needs; `q` is the shift of the product. -/
structure Pre where
  off : ℕ
  k : ℕ
  one : ℕ
  low : ℕ
  top : ℕ
  lim : ℕ
  pad : ℕ
  mask : ℕ
  oq : ℕ
  dif : ℕ
  s : ℕ
noncomputable def pre (S : Shape) : Pre :=
  ⟨S.F.off,S.F.k,S.F.one,S.F.low,S.F.top,S.lim,S.pad,
    Nat.mul S.F.one (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ S.F.k) S.s)) 1),FR.offq S S.s,Nat.sub S.F.off (FR.offq S S.s),S.s⟩
noncomputable def preK {α : Type} (S : Shape) (g : Pre → α) : α :=
  Shape.rec (motive := fun _ => α) (fun F _ s lim pad _ =>
    Fmt.rec (motive := fun _ => α) (fun k one off low top =>
    sN off fun off => sN k fun k => sN one fun one => sN low fun low => sN top fun top => sN lim fun lim =>
    sN pad fun pad => sN s fun s => sN (Nat.mul one (Nat.pow 2 (Nat.sub k s))) fun oq =>
    sN (Nat.mul one (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ k) s)) 1)) fun mask => sN (Nat.sub off oq) fun dif =>
    g ⟨off,k,one,low,top,lim,pad,mask,oq,dif,s⟩) F) S
theorem preK_eq {α : Type} (S : Shape) (g : Pre → α) : preK S g = g (pre S) := by
  obtain ⟨⟨k,one,off,low,top⟩,L,s,lim,pad,unit⟩ := S
  simp only [preK,sN_eq]
  rfl

/-- Sum of the absolute digits from the raised value. -/
noncomputable def szN (K : Pre) (u : ℕ) : ℕ :=
  Nat.add (Nat.mod (Nat.land u (Nat.mul (Nat.land (Nat.shiftRight u K.k) K.one) K.low)) K.top)
    (Nat.mod (Nat.sub (Nat.add (Nat.land u (Nat.mul (Nat.land (Nat.shiftRight u K.k) K.one) K.low)) K.off) u) K.top)
noncomputable def cutQ (K : Pre) (N : ℤ) : ℕ := Nat.land (Nat.shiftRight (FR.toN (FR.add N (Int.ofNat K.off))) K.s) K.mask
/-- `Shape.down` for the shift of the products. -/
noncomputable def downQ (K : Pre) (P : Q) : Q :=
  Bool.rec (motive := fun _ => Q) ⟨Int.ofNat 0,Int.ofNat 0,Int.ofNat 0,0,0,Nat.succ (Nat.shiftRight (FR.mag P) K.s)⟩
    (⟨FR.shr P.a K.s,FR.zsub (cutQ K P.b) K.oq,FR.zsub (cutQ K P.c) K.oq,szN K (Nat.add (cutQ K P.b) K.dif),szN K (Nat.add (cutQ K P.c) K.dif),
      Nat.add (Nat.shiftRight P.r K.s) K.pad⟩) (Bool.and (Nat.blt P.w K.lim) (Nat.blt P.z K.lim))
theorem offq_le {S : Shape} (hS : S.Fits) (q : ℕ) : FR.offq S q ≤ S.F.off := by
  rw [hS.fmt.off]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
theorem downQ_eq {S : Shape} (hS : S.Fits) (P : Q) : downQ (pre S) P = S.down S.s P := by
  rw [←FR.downA_eq,←FR.downB_eq S (offq_le hS _)]
  rfl
noncomputable def qK {α : Type} (P : Q) (g : ℤ → ℤ → ℤ → ℕ → ℕ → ℕ → α) : α := Q.rec (motive := fun _ => α) g P
theorem qK_eq {α : Type} (P : Q) (g : ℤ → ℤ → ℤ → ℕ → ℕ → ℕ → α) : qK P g = g P.a P.b P.c P.w P.z P.r := rfl
/-- **The product.** Only the entries of the result are forced: the kernel keeps the values of equal terms itself, and
forcing a long number costs about as much as an operation. -/
noncomputable def mulK {α : Type} (K : Pre) (P R : Q) (g : Q → α) : α := (downQ K (FR.raw P R)).fc g
theorem mulK_eq {α : Type} {S : Shape} (hS : S.Fits) (P R : Q) (g : Q → α) :
    mulK (pre S) P R g = g (S.mul P R) := by
  rw [mulK,Q.fc_eq,downQ_eq hS,FR.raw_eq]
  rfl
noncomputable def szK {α : Type} (K : Pre) (u : ℕ) (g : ℕ → α) : α := sN (szN K u) g
theorem szK_eq {α : Type} (S : Shape) (u : ℕ) (g : ℕ → α) : szK (pre S) u g = g (FR.sizeU S u) := by
  rw [szK,sN_eq]; rfl
/-- Sum of the absolute digits. -/
noncomputable def sizK {α : Type} (K : Pre) (N : ℤ) (g : ℕ → α) : α :=
  Int.rec (motive := fun _ => α) (fun u => szK K u g)
    (fun _ => sN (Nat.add (Nat.mod (Nat.land 0 (Nat.mul (Nat.land (Nat.shiftRight 0 K.k) K.one) K.low)) K.top)
      (Nat.mod (FR.abs N) K.top)) g) (FR.add N (Int.ofNat K.off))
theorem sizK_eq {α : Type} (S : Shape) (N : ℤ) (g : ℕ → α) : sizK (pre S) N g = g (S.F.size N) := by
  rw [←FR.size_eq]
  unfold sizK FR.size
  rw [show (pre S).off = S.F.off from rfl]
  generalize FR.add N (Int.ofNat S.F.off) = t
  cases t with
  | ofNat u => exact szK_eq S u g
  | negSucc u => exact sN_eq _ g
/-- `Shape.tidy`; the argument must be a literal. -/
noncomputable def tidyK {α : Type} (K : Pre) (A : Q) (g : Q → α) : α :=
  qK A fun a b c w z r => Bool.rec (motive := fun _ => α) (g ⟨a,b,c,w,z,r⟩)
    (sizK K b fun w => sizK K c fun z => g ⟨a,b,c,w,z,r⟩) (Bool.and (Nat.blt w K.lim) (Nat.blt z K.lim))
theorem tidyK_eq {α : Type} (S : Shape) (A : Q) (g : Q → α) : tidyK (pre S) A g = g (S.tidy A) := by
  unfold tidyK Shape.tidy
  rw [qK_eq]
  rw [show (pre S).lim = S.lim from rfl]
  change _ = g (bif Bool.and (Nat.blt A.w S.lim) (Nat.blt A.z S.lim) then _ else _)
  generalize Bool.and (Nat.blt A.w S.lim) (Nat.blt A.z S.lim) = t
  cases t
  · rfl
  · simp only [sizK_eq]; rfl
end W10
