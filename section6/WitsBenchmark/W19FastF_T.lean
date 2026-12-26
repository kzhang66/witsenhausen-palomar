/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W19FastA_M

@[expose] public section

/-! The end of a segment in the form that the kernel runs, and the packed segment evaluator. -/
namespace W19
set_option autoImplicit false

/-! ### Rounding -/
noncomputable def raiseL (f : Fmt) (N : ℤ) : ℕ :=
  Int.rec (motive := fun _ => ℕ) (fun n => Nat.add n f.off) (fun n => Nat.sub f.off (Nat.succ n)) N
theorem raiseL_eq (f : Fmt) (N : ℤ) : raiseL f N = f.raise N := by
  cases N with
  | ofNat n =>
    show n+f.off = (((n:ℕ):ℤ)+f.off).toNat
    rw [←Nat.cast_add,Int.toNat_natCast]
  | negSucc n =>
    show f.off-(n+1) = (Int.negSucc n+f.off).toNat
    rw [Int.negSucc_eq]
    omega
noncomputable def cutQ (f : Fmt) (q : ℕ) (N : ℤ) : ℤ :=
  subZ (Nat.land (Nat.shiftRight (raiseL f N) q) (Nat.mul f.one (Nat.pred (Nat.pow 2 (Nat.sub (Nat.succ f.k) q)))))
    (Nat.mul f.one (Nat.pow 2 (Nat.sub f.k q)))
theorem cutQ_eq (f : Fmt) (q : ℕ) (N : ℤ) : cutQ f q N = f.cut q N := by
  unfold cutQ
  rw [subZ_eq,raiseL_eq]
  rfl
noncomputable def subT (p : ℕ) (N : ℤ) : ℕ :=
  Int.rec (motive := fun _ => ℕ) (fun n => Nat.sub p n) (fun n => Nat.add p (Nat.succ n)) N
theorem subT_eq (p : ℕ) (N : ℤ) : subT p N = ((p:ℤ)-N).toNat := by
  cases N with
  | ofNat n =>
    show p-n = ((p:ℤ)-((n:ℕ):ℤ)).toNat
    omega
  | negSucc n =>
    show p+(n+1) = ((p:ℤ)-Int.negSucc n).toNat
    rw [Int.negSucc_eq]
    omega
noncomputable def posL (f : Fmt) (U : ℕ) : ℕ := Nat.land U (Nat.mul (Nat.land (Nat.shiftRight U f.k) f.one) f.low)
noncomputable def sizeL (f : Fmt) (N : ℤ) : ℕ :=
  Nat.add (Nat.mod (posL f (raiseL f N)) f.top) (Nat.mod (subT (posL f (raiseL f N)) N) f.top)
theorem sizeL_eq (f : Fmt) (N : ℤ) : sizeL f N = f.size N := by
  unfold sizeL
  rw [subT_eq,raiseL_eq]
  rfl
noncomputable def shrL (q : ℕ) (a : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.shiftRight n q)) (fun n => Int.negSucc (Nat.shiftRight n q)) a
theorem shrL_eq (q : ℕ) (a : ℤ) : shrL q a = Int.shiftRight a q := by cases a <;> rfl

noncomputable def downL (S : Shape) (q : ℕ) (P : Q) : Q :=
  Bool.rec (motive := fun _ => Q) ⟨0,0,0,0,0,Nat.succ (Nat.shiftRight P.magL q)⟩
    ⟨shrL q P.a,cutQ S.F q P.b,cutQ S.F q P.c,sizeL S.F (cutQ S.F q P.b),sizeL S.F (cutQ S.F q P.c),
      Nat.add (Nat.shiftRight P.r q) S.pad⟩ (and (Nat.blt P.w S.lim) (Nat.blt P.z S.lim))
theorem downL_eq (S : Shape) (q : ℕ) (P : Q) : downL S q P = S.down q P := by
  unfold downL Shape.down
  simp only [shrL_eq,cutQ_eq,sizeL_eq,Q.magL_eq]
  cases (Nat.blt P.w S.lim && Nat.blt P.z S.lim) <;> rfl
noncomputable def tidyL (S : Shape) (P : Q) : Q :=
  Bool.rec (motive := fun _ => Q) P ⟨P.a,P.b,P.c,sizeL S.F P.b,sizeL S.F P.c,P.r⟩
    (and (Nat.blt P.w S.lim) (Nat.blt P.z S.lim))
theorem tidyL_eq (S : Shape) (P : Q) : tidyL S P = S.tidy P := by
  unfold tidyL Shape.tidy
  simp only [sizeL_eq]
  cases (Nat.blt P.w S.lim && Nat.blt P.z S.lim) <;> rfl

/-! ### Columns -/
/-- `A + k*q` with `p` more units of remainder. -/
noncomputable def accL (A q : Q) (k : ℤ) (p : ℕ) : Q :=
  ⟨addZ A.a (mulZ k q.a),addZ A.b (mulZ k q.b),addZ A.c (mulZ k q.c),Nat.add A.w (Nat.mul (absN k) q.w),
    Nat.add A.z (Nat.mul (absN k) q.z),Nat.add (Nat.add A.r (Nat.mul (absN k) q.r)) p⟩
theorem accL_eq (A q : Q) (k : ℤ) (p : ℕ) : accL A q k p = (A.add (q.times k)).pad p := by
  unfold accL
  simp only [addZ_eq,mulZ_eq,absN_eq]
  rfl
def two60 : ℤ := Int.ofNat (Nat.pow 2 60)
theorem two60_eq : two60 = 2^60 := by unfold two60; norm_num
noncomputable def foldL {β : Type} (f : Q → β → Q) (l : List β) (A : Q) : Q :=
  List.rec (motive := fun _ => Q → Q) (fun A => A) (fun b _ ih A => ih (f A b)) l A
theorem foldL_eq {β : Type} (f g : Q → β → Q) (h : ∀ A b, f A b = g A b) (l : List β) (A : Q) :
    foldL f l A = l.foldl g A := by
  induction l generalizing A with
  | nil => rfl
  | cons b l ih =>
    show foldL f l (f A b) = _
    rw [ih,h]
    rfl
noncomputable def mapL {β γ : Type} (f : β → γ) (l : List β) : List γ :=
  List.rec (motive := fun _ => List γ) [] (fun b _ ih => f b :: ih) l
theorem mapL_eq {β γ : Type} (f : β → γ) (l : List β) : mapL f l = l.map f := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show f b :: mapL f l = _
    rw [ih]
    rfl
noncomputable def getL {β : Type} (d : β) (l : List β) (i : ℕ) : β :=
  Nat.rec (motive := fun _ => List β → β) (fun l => List.rec (motive := fun _ => β) d (fun b _ _ => b) l)
    (fun _ ih l => List.rec (motive := fun _ => β) d (fun _ t _ => ih t) l) i l
theorem getL_eq {β : Type} (d : β) (l : List β) (i : ℕ) : getL d l i = l.getD i d := by
  induction i generalizing l with
  | zero => cases l <;> rfl
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons b t => exact ih t

section close
variable (P : Panel) (g : Seg)
/-- One entry of `lineS`. -/
noncomputable def cellL (row : List (List ℤ)) (d jump : List (ℕ × Q)) (e c : ℕ) : Q :=
  ((downL P.S 60 (foldL (fun A x => accL A x.2 (getL 0 (getL [] row x.1) c) x.2.magL) d
    (foldL (fun A x => Bool.rec (motive := fun _ => Q) A (accL A x.2 two60 0) (Nat.beq x.1 c)) jump zeroQ))).pad 16).pad e
theorem cellL_eq (d jump : List (ℕ × Q)) (e i c : ℕ) :
    cellL P (P.diff.getD i []) d jump e c = ((P.S.down 60 (d.foldl (fun (A : Q) (e : ℕ × Q) =>
      (A.add (e.2.times (((P.diff.getD i []).getD e.1 []).getD c 0))).pad e.2.mag)
        (jump.foldl (fun (A : Q) (e : ℕ × Q) => bif Nat.beq e.1 c then A.add (e.2.times (2^60)) else A) zeroQ))).pad 16).pad e := by
  unfold cellL
  have h₁ : ∀ (A : Q) (x : ℕ × Q), accL A x.2 (getL 0 (getL [] (P.diff.getD i []) x.1) c) x.2.magL =
      (A.add (x.2.times (((P.diff.getD i []).getD x.1 []).getD c 0))).pad x.2.mag := fun A x => by
    rw [accL_eq,getL_eq,getL_eq,Q.magL_eq]
  have h₂ : ∀ (A : Q) (x : ℕ × Q), Bool.rec (motive := fun _ => Q) A (accL A x.2 two60 0) (Nat.beq x.1 c) =
      bif Nat.beq x.1 c then A.add (x.2.times (2^60)) else A := fun A x => by
    cases Nat.beq x.1 c
    · rfl
    · show accL A x.2 two60 0 = _
      rw [accL_eq,two60_eq]
      rfl
  rw [downL_eq,foldL_eq _ _ h₁,foldL_eq _ _ h₂]
noncomputable def lineL (x : List (List Q)) (l cell : ℕ) : List Q :=
  mapL (cellL P (getL [] P.diff cell)
    (List.zipWith (fun (k : ℕ) (s : List Q) => (k,getL zeroQ s l)) g.near x)
    (List.zipWith (fun (e : ℕ × Bool) (s : List Q) => (e.1,getL zeroQ s l)) g.src (x.drop g.near.length))
    (getL zeroQ (getL [] x (g.near.length+g.src.length)) l).magL) (List.range P.U)


end close
end W19
