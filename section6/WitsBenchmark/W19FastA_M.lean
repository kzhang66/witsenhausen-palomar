/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W19Eval

@[expose] public section

/-! ### W19FastA -/
section
/-! Packed accumulation: definitions. A value `q` is held as one integer `core q` (blocks for the
linear digits, the quadratic digits and the constant term); a list of values is held as one integer
with one lane per entry. The forms that the kernel runs (`...L`) are written with recursors and stay
unevaluated until used; each has an equation to its plain form. -/
namespace W19
set_option autoImplicit false

/-! ### Forcing and integer operations with few kernel steps -/
/-- Evaluate a natural number before passing it on. -/
noncomputable def sN {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k 0) (fun m _ => k (Nat.succ m)) n
noncomputable def sZ {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  Int.rec (motive := fun _ => α) (fun n => sN n fun n => k (Int.ofNat n))
    (fun n => sN n fun n => k (Int.negSucc n)) z
theorem sN_eq {α : Type} (n : ℕ) (k : ℕ → α) : sN n k = k n := by cases n <;> rfl
theorem sZ_eq {α : Type} (z : ℤ) (k : ℤ → α) : sZ z k = k z := by
  cases z with
  | ofNat n => exact sN_eq n fun n => k (.ofNat n)
  | negSucc n => exact sN_eq n fun n => k (.negSucc n)

/-- `m - n` as an integer. -/
noncomputable def subZ (m n : ℕ) : ℤ :=
  Bool.rec (motive := fun _ => ℤ) (Int.negSucc (Nat.pred (Nat.sub n m))) (Int.ofNat (Nat.sub m n)) (Nat.ble n m)
theorem subZ_eq (m n : ℕ) : subZ m n = (m:ℤ)-n := by
  unfold subZ
  cases h : Nat.ble n m
  · have h₁ : m < n := by
      by_contra hc
      rw [Nat.ble_eq_true_of_le (Nat.le_of_not_lt hc)] at h
      exact Bool.noConfusion h
    show Int.negSucc (Nat.pred (n-m)) = _
    rw [Int.negSucc_eq]
    have h₂ : Nat.pred (n-m)+1 = n-m := Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt h₁)
    have h₃ : ((Nat.pred (n-m):ℕ):ℤ)+1 = ((n-m:ℕ):ℤ) := by exact_mod_cast h₂
    rw [h₃,Nat.cast_sub h₁.le]
    ring
  · have h₁ : n ≤ m := Nat.le_of_ble_eq_true h
    show Int.ofNat (m-n) = _
    exact Nat.cast_sub h₁

noncomputable def addZ (x y : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.add m n)) (fun n => subZ m (Nat.succ n)) y)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => subZ n (Nat.succ m))
      (fun n => Int.negSucc (Nat.succ (Nat.add m n))) y) x
theorem addZ_eq (x y : ℤ) : addZ x y = x+y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => rfl
    | negSucc n =>
      show subZ m (n+1) = _
      rw [subZ_eq,Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
  | negSucc m =>
    cases y with
    | ofNat n =>
      show subZ n (m+1) = _
      rw [subZ_eq,Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
    | negSucc n => rfl

/-- `-n` as an integer. -/
noncomputable def negZ (n : ℕ) : ℤ := Nat.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun m _ => Int.negSucc m) n
theorem negZ_eq (n : ℕ) : negZ n = -(n:ℤ) := by cases n <;> rfl

noncomputable def mulZ (x y : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.mul m n)) (fun n => negZ (Nat.mul m (Nat.succ n))) y)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => negZ (Nat.mul (Nat.succ m) n))
      (fun n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) y) x
theorem mulZ_eq (x y : ℤ) : mulZ x y = x*y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => rfl
    | negSucc n =>
      show negZ (m*(n+1)) = _
      rw [negZ_eq,Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
  | negSucc m =>
    cases y with
    | ofNat n =>
      show negZ ((m+1)*n) = _
      rw [negZ_eq,Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
    | negSucc n => rfl

/-- `2^q*x`. -/
noncomputable def shlZ (q : ℕ) (x : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.shiftLeft n q))
    (fun n => negZ (Nat.shiftLeft (Nat.succ n) q)) x
theorem shlZ_eq (q : ℕ) (x : ℤ) : shlZ q x = 2^q*x := by
  cases x with
  | ofNat n =>
    show ((n <<< q:ℕ):ℤ) = _
    rw [Nat.shiftLeft_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
  | negSucc n =>
    show negZ ((n+1) <<< q) = _
    rw [negZ_eq,Nat.shiftLeft_eq,Int.negSucc_eq]; push_cast; ring

/-! ### Packed rows -/
/-- `b + 2^U*c`. -/
def Q.low (U : ℕ) (q : Q) : ℤ := q.b+2^U*q.c
/-- `b + 2^U*c + 2^(U+V)*a`. -/
def Q.core (U V : ℕ) (q : Q) : ℤ := q.b+2^U*(q.c+2^V*q.a)
def Q.sn (q : Q) : ℕ := q.w+q.z
def Q.hn (q : Q) : ℕ := q.a.natAbs+(q.w+q.z)
/-- A list of values: `a`, `b`, `low` in lanes of `X` bits, the norms in lanes of `K` bits and the sum of
all magnitudes. -/
structure LP where
  a : ℤ
  b : ℤ
  e : ℤ
  m : ℕ
  h : ℕ
  s : ℕ
  w : ℕ
  t : ℕ
/-- One value as a factor. -/
structure SP where
  x : ℤ
  a : ℤ
  b : ℤ
  m : ℕ
  h : ℕ
  s : ℕ
  w : ℕ
/-- An accumulator: lanes of `X` bits, remainders in lanes of `K` bits, bound of all magnitudes. -/
structure Col where
  x : ℤ
  r : ℕ
  m : ℕ
def packZ {β : Type} (K : ℕ) (f : β → ℤ) : List β → ℤ
  | [] => 0
  | q::l => f q + 2^K*packZ K f l
def packN {β : Type} (K : ℕ) (f : β → ℕ) : List β → ℕ
  | [] => 0
  | q::l => f q + 2^K*packN K f l
def LP.of (K U X : ℕ) (l : List Q) : LP :=
  ⟨packZ X Q.a l,packZ X Q.b l,packZ X (Q.low U) l,packN K Q.mag l,packN K Q.hn l,packN K Q.sn l,packN K Q.w l,
    (l.map Q.mag).sum⟩
def SP.of (U V : ℕ) (q : Q) : SP := ⟨q.core U V,q.a,q.b,q.mag,q.hn,q.sn,q.w⟩
def Col.of (K U V X : ℕ) (l : List Q) : Col := ⟨packZ X (Q.core U V) l,packN K Q.r l,(l.map Q.mag).sum⟩
def Col.zero : Col := ⟨0,0,0⟩
/-- Add the raw products of all packed values with the factor `s`. -/
def Col.step (U : ℕ) (L : LP) (A : Col) (s : SP) : Col :=
  ⟨A.x+(L.a*s.x+L.e*s.a+2^U*(L.b*s.b)),A.r+(L.m*s.m+L.s*s.s-(L.h*s.h+L.w*s.w)),A.m+L.t*s.m⟩
def Col.plus (A B : Col) : Col := ⟨A.x+B.x,A.r+B.r,A.m+B.m⟩

/-! Lazy forms. -/
noncomputable def absN (x : ℤ) : ℕ := Int.rec (motive := fun _ => ℕ) (fun n => n) (fun n => Nat.succ n) x
theorem absN_eq (x : ℤ) : absN x = x.natAbs := by cases x <;> rfl
noncomputable def posN (x : ℤ) : ℕ := Int.rec (motive := fun _ => ℕ) (fun n => n) (fun _ => 0) x
noncomputable def negN (x : ℤ) : ℕ := Int.rec (motive := fun _ => ℕ) (fun _ => 0) (fun n => Nat.succ n) x
theorem pos_neg (x : ℤ) : ((posN x:ℕ):ℤ)-(negN x:ℕ) = x := by
  cases x with
  | ofNat n => show ((n:ℕ):ℤ)-((0:ℕ):ℤ) = _; simp
  | negSucc n => show ((0:ℕ):ℤ)-((n+1:ℕ):ℤ) = _; rw [Int.negSucc_eq]; push_cast; ring
noncomputable def packL {β : Type} (K : ℕ) (f : β → ℕ) (l : List β) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun q _ ih => Nat.add (Nat.shiftLeft ih K) (f q)) l
theorem packL_eq {β : Type} (K : ℕ) (f : β → ℕ) (l : List β) : packL K f l = packN K f l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    show (packL K f l) <<< K + f q = _
    rw [ih,Nat.shiftLeft_eq,packN]
    ring
/-- Signed lanes from the positive and the negative parts. -/
noncomputable def packS {β : Type} (K : ℕ) (f : β → ℤ) (l : List β) : ℤ :=
  subZ (packL K (fun q => posN (f q)) l) (packL K (fun q => negN (f q)) l)
theorem packS_eq {β : Type} (K : ℕ) (f : β → ℤ) (l : List β) : packS K f l = packZ K f l := by
  unfold packS
  rw [subZ_eq,packL_eq,packL_eq]
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [packN,packN,packZ,←ih]
    have := pos_neg (f q)
    push_cast
    linear_combination this
noncomputable def sumL {β : Type} (f : β → ℕ) (l : List β) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun q _ ih => Nat.add (f q) ih) l
theorem sumL_eq {β : Type} (f : β → ℕ) (l : List β) : sumL f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons q l ih => rw [List.map_cons,List.sum_cons,←ih]; rfl
noncomputable def Q.lowL (U : ℕ) (q : Q) : ℤ := addZ q.b (shlZ U q.c)
noncomputable def Q.coreL (U V : ℕ) (q : Q) : ℤ := addZ q.b (shlZ U (addZ q.c (shlZ V q.a)))
noncomputable def Q.snL (q : Q) : ℕ := Nat.add q.w q.z
noncomputable def Q.hnL (q : Q) : ℕ := Nat.add (absN q.a) q.snL
noncomputable def Q.magL (q : Q) : ℕ := Nat.add q.hnL q.r
theorem Q.lowL_eq (U : ℕ) : Q.lowL U = Q.low U := by funext q; simp only [Q.lowL,addZ_eq,shlZ_eq,Q.low]
theorem Q.coreL_eq (U V : ℕ) : Q.coreL U V = Q.core U V := by
  funext q; simp only [Q.coreL,addZ_eq,shlZ_eq,Q.core]
theorem Q.hnL_eq : Q.hnL = Q.hn := by funext q; simp only [Q.hnL,absN_eq]; rfl
theorem Q.magL_eq : Q.magL = Q.mag := by funext q; simp only [Q.magL,Q.hnL_eq]; rfl
theorem Q.snL_eq : Q.snL = Q.sn := rfl
noncomputable def LP.ofL (K U X : ℕ) (l : List Q) : LP :=
  ⟨packS X Q.a l,packS X Q.b l,packS X (Q.lowL U) l,packL K Q.magL l,packL K Q.hnL l,packL K Q.snL l,packL K Q.w l,
    sumL Q.magL l⟩
theorem LP.ofL_eq (K U X : ℕ) (l : List Q) : LP.ofL K U X l = LP.of K U X l := by
  simp only [LP.ofL,packS_eq,packL_eq,sumL_eq,Q.lowL_eq,Q.magL_eq,Q.hnL_eq,Q.snL_eq,LP.of]
noncomputable def SP.ofL (U V : ℕ) (q : Q) : SP := ⟨q.coreL U V,q.a,q.b,q.magL,q.hnL,q.snL,q.w⟩
theorem SP.ofL_eq (U V : ℕ) : SP.ofL U V = SP.of U V := by
  funext q; simp only [SP.ofL,Q.coreL_eq,Q.magL_eq,Q.hnL_eq,Q.snL_eq,SP.of]
noncomputable def Col.ofL (K U V X : ℕ) (l : List Q) : Col :=
  ⟨packS X (Q.coreL U V) l,packL K Q.r l,sumL Q.magL l⟩
theorem Col.ofL_eq (K U V X : ℕ) (l : List Q) : Col.ofL K U V X l = Col.of K U V X l := by
  simp only [Col.ofL,packS_eq,packL_eq,sumL_eq,Q.coreL_eq,Q.magL_eq,Col.of]
noncomputable def Col.stepL (U : ℕ) (L : LP) (A : Col) (s : SP) : Col :=
  ⟨addZ A.x (addZ (addZ (mulZ L.a s.x) (mulZ L.e s.a)) (shlZ U (mulZ L.b s.b))),
    Nat.add A.r (Nat.sub (Nat.add (Nat.mul L.m s.m) (Nat.mul L.s s.s)) (Nat.add (Nat.mul L.h s.h) (Nat.mul L.w s.w))),
    Nat.add A.m (Nat.mul L.t s.m)⟩
theorem Col.stepL_eq (U : ℕ) (L : LP) (A : Col) (s : SP) : Col.stepL U L A s = Col.step U L A s := by
  simp only [Col.stepL,addZ_eq,mulZ_eq,shlZ_eq]; rfl
noncomputable def Col.plusL (A B : Col) : Col := ⟨addZ A.x B.x,Nat.add A.r B.r,Nat.add A.m B.m⟩
theorem Col.plusL_eq (A B : Col) : A.plusL B = A.plus B := by simp only [Col.plusL,addZ_eq]; rfl
noncomputable def stepsL (U : ℕ) (L : LP) (A : List Col) (s : List SP) : List Col :=
  List.rec (motive := fun _ => List SP → List Col) (fun _ => [])
    (fun A _ ih s => List.rec (motive := fun _ => List Col) [] (fun s t _ => Col.stepL U L A s :: ih t) s) A s
theorem stepsL_eq (U : ℕ) (L : LP) (A : List Col) (s : List SP) :
    stepsL U L A s = List.zipWith (Col.step U L) A s := by
  induction A generalizing s with
  | nil => rfl
  | cons A l ih =>
    cases s with
    | nil => rfl
    | cons s t =>
      show Col.stepL U L A s :: stepsL U L l t = _
      rw [Col.stepL_eq,ih]
      rfl

/-! ### Rows -/
/-- State of a run: one accumulator per source, one for the slope terms. -/
structure St where
  cols : List Col
  g : Col
  ok : Bool
/-- A row passes its packed coefficients, its source terms and its packed slope terms to the
continuation, or stops the run. -/
abbrev RowFn := ℤ → (LP → List SP → Col → St) → St → St
noncomputable def runF (U : ℕ) (row : RowFn) : ℕ → ℤ → List Col → Col → St
  | 0,_,A,G => ⟨A,G,true⟩
  | n+1,j,A,G => row j (fun L s E => sZ (addZ j 1) fun j => runF U row n j (stepsL U L A s) (G.plusL E)) ⟨A,G,false⟩

/-! ### Reading the accumulators -/
/-- Signed digit in the lowest lane, and the rest. -/
def lowZ (X : ℕ) (t : ℤ) : ℤ := (t+2^(X-1))%2^X-2^(X-1)
def highZ (X : ℕ) (t : ℤ) : ℤ := (t+2^(X-1))/2^X
def unpackQ (U V m : ℕ) (t : ℤ) (r : ℕ) : Q := ⟨highZ V (highZ U t),lowZ U t,lowZ V (highZ U t),m,m,r⟩
/-- The first `n` slots of an accumulator, each passed through `op`. -/
def slots (op : Q → Q) (K U V X m : ℕ) : ℕ → ℤ → ℕ → List Q
  | 0,_,_ => []
  | n+1,x,r => op (unpackQ U V m (lowZ X x) (r%2^K)) :: slots op K U V X m n (highZ X x) (r/2^K)

noncomputable def lowL (H P : ℕ) (t : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ) (fun n => subZ (Nat.mod (Nat.add n H) P) H)
    (fun n => Bool.rec (motive := fun _ => ℤ) (subZ (Nat.pred H) (Nat.mod (Nat.sub n H) P))
      (subZ (Nat.mod (Nat.sub (Nat.pred H) n) P) H) (Nat.blt n H)) t
noncomputable def highL (H P : ℕ) (t : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.div (Nat.add n H) P))
    (fun n => Bool.rec (motive := fun _ => ℤ) (Int.negSucc (Nat.div (Nat.sub n H) P))
      (Int.ofNat (Nat.div (Nat.sub (Nat.pred H) n) P)) (Nat.blt n H)) t
theorem cut_unique {X : ℕ} {t h r : ℤ} (e : t+2^(X-1) = r+2^X*h) (h₀ : 0 ≤ r) (h₁ : r < 2^X) :
    lowZ X t = r-2^(X-1) ∧ highZ X t = h := by
  have hp : (0:ℤ) < 2^X := by positivity
  have := (Int.ediv_emod_unique hp (a:=t+2^(X-1)) (r:=r) (q:=h)).mpr ⟨e.symm,h₀,h₁⟩
  exact ⟨by rw [lowZ,this.2],this.1⟩
theorem cutL_eq {X : ℕ} (hX : 1 ≤ X) (t : ℤ) :
    lowL (2^(X-1)) (2^X) t = lowZ X t ∧ highL (2^(X-1)) (2^X) t = highZ X t := by
  have hP : (2:ℕ)^X = 2*2^(X-1) := by rw [←pow_succ',Nat.sub_add_cancel hX]
  have hPz : (2:ℤ)^X = 2*2^(X-1) := by exact_mod_cast hP
  have hH : 0 < 2^(X-1) := by positivity
  have hp : 0 < 2^X := by positivity
  have hc : ((2^(X-1):ℕ):ℤ) = 2^(X-1) := by push_cast; rfl
  have hc' : ((2^X:ℕ):ℤ) = 2^X := by push_cast; rfl
  cases t with
  | ofNat n =>
    have h₁ := Nat.mod_add_div (n+2^(X-1)) (2^X)
    have h₂ := cut_unique (X:=X) (t:=Int.ofNat n) (h:=(((n+2^(X-1))/2^X:ℕ):ℤ)) (r:=(((n+2^(X-1))%2^X:ℕ):ℤ))
      (by rw [←hc,←hc',Int.ofNat_eq_coe]; exact_mod_cast h₁.symm) (Int.natCast_nonneg _)
      (by rw [←hc']; exact_mod_cast Nat.mod_lt _ hp)
    rw [h₂.1,h₂.2,←hc]
    exact ⟨subZ_eq _ _,rfl⟩
  | negSucc n =>
    have e₁ : lowL (2^(X-1)) (2^X) (Int.negSucc n) = @Bool.rec (fun _ => ℤ)
      (subZ (Nat.pred (2^(X-1))) (Nat.mod (Nat.sub n (2^(X-1))) (2^X)))
      (subZ (Nat.mod (Nat.sub (Nat.pred (2^(X-1))) n) (2^X)) (2^(X-1))) (Nat.blt n (2^(X-1))) := rfl
    have e₂ : highL (2^(X-1)) (2^X) (Int.negSucc n) = @Bool.rec (fun _ => ℤ)
      (Int.negSucc (Nat.div (Nat.sub n (2^(X-1))) (2^X)))
      (Int.ofNat (Nat.div (Nat.sub (Nat.pred (2^(X-1))) n) (2^X))) (Nat.blt n (2^(X-1))) := rfl
    rw [e₁,e₂]
    cases hb : Nat.blt n (2^(X-1))
    · have hn : 2^(X-1) ≤ n := by
        by_contra hc
        rw [Nat.blt_eq.mpr (Nat.lt_of_not_le hc)] at hb
        exact Bool.noConfusion hb
      have h₁ := Nat.mod_add_div (n-2^(X-1)) (2^X)
      have hm := Nat.mod_lt (n-2^(X-1)) hp
      set q := (n-2^(X-1))/2^X with hq
      set r := (n-2^(X-1))%2^X with hr
      have h₃ : ((n-2^(X-1):ℕ):ℤ) = r+2^X*q := by rw [←hc']; exact_mod_cast h₁.symm
      rw [Nat.cast_sub hn,hc] at h₃
      have h₂ := cut_unique (X:=X) (t:=Int.negSucc n) (h:=Int.negSucc q) (r:=2^X-1-r)
        (by rw [Int.negSucc_eq,Int.negSucc_eq]; linear_combination -h₃)
        (by have : (r:ℤ) < 2^X := by rw [←hc']; exact_mod_cast hm
            linarith) (by have := Int.natCast_nonneg r; linarith)
      rw [h₂.1,h₂.2]
      refine ⟨(subZ_eq _ _).trans ?_,rfl⟩
      show (((2^(X-1)-1:ℕ):ℤ)-(r:ℕ)) = _
      rw [Nat.cast_sub hH,hc,hPz]
      push_cast
      ring
    · have hn : n < 2^(X-1) := Nat.blt_eq.mp hb
      have h₁ := Nat.mod_add_div ((2^(X-1)-1)-n) (2^X)
      have hm := Nat.mod_lt ((2^(X-1)-1)-n) hp
      set q := ((2^(X-1)-1)-n)/2^X with hq
      set r := ((2^(X-1)-1)-n)%2^X with hr
      have h₃ : (((2^(X-1)-1)-n:ℕ):ℤ) = r+2^X*q := by rw [←hc']; exact_mod_cast h₁.symm
      rw [Nat.cast_sub (by omega),Nat.cast_sub hH,hc] at h₃
      have h₂ := cut_unique (X:=X) (t:=Int.negSucc n) (h:=(q:ℤ)) (r:=(r:ℤ))
        (by rw [Int.negSucc_eq]; push_cast at h₃; linear_combination h₃)
        (Int.natCast_nonneg _) (by rw [←hc']; exact_mod_cast hm)
      rw [h₂.1,h₂.2]
      refine ⟨(subZ_eq _ _).trans ?_,rfl⟩
      rw [hc]
      rfl

noncomputable def unpackL (HU PU HV PV m : ℕ) (t : ℤ) (r : ℕ) : Q :=
  ⟨highL HV PV (highL HU PU t),lowL HU PU t,lowL HV PV (highL HU PU t),m,m,r⟩
noncomputable def slotsL (op : Q → Q) (Y HU PU HV PV HX PX m : ℕ) (n : ℕ) (x : ℤ) (r : ℕ) : List Q :=
  Nat.rec (motive := fun _ => ℤ → ℕ → List Q) (fun _ _ => [])
    (fun _ ih x r => op (unpackL HU PU HV PV m (lowL HX PX x) (Nat.mod r Y)) :: ih (highL HX PX x) (Nat.div r Y)) n x r
theorem slotsL_eq (op : Q → Q) {U V X : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hX : 1 ≤ X) (K m n : ℕ) (x : ℤ) (r : ℕ) :
    slotsL op (2^K) (2^(U-1)) (2^U) (2^(V-1)) (2^V) (2^(X-1)) (2^X) m n x r = slots op K U V X m n x r := by
  induction n generalizing x r with
  | zero => rfl
  | succ n ih =>
    have h : slotsL op (2^K) (2^(U-1)) (2^U) (2^(V-1)) (2^V) (2^(X-1)) (2^X) m (n+1) x r =
      op (unpackL (2^(U-1)) (2^U) (2^(V-1)) (2^V) m (lowL (2^(X-1)) (2^X) x) (Nat.mod r (2^K))) ::
        slotsL op (2^K) (2^(U-1)) (2^U) (2^(V-1)) (2^V) (2^(X-1)) (2^X) m n (highL (2^(X-1)) (2^X) x)
          (Nat.div r (2^K)) := rfl
    rw [h,ih]
    simp only [unpackL,(cutL_eq hU _).1,(cutL_eq hU _).2,(cutL_eq hV _).1,(cutL_eq hV _).2,(cutL_eq hX _).1,
      (cutL_eq hX _).2]
    rfl
end W19
end

/-! ### W19FastP -/
section
/-! Integer operations by recursors, and the operations on `Q` written with them. Every fast form
is equal to the plain one, so results are the same numbers; only the kernel work is smaller. -/
namespace W19
namespace FR
set_option autoImplicit false

/-! ### Integers -/
/-- `-n`. -/
noncomputable def zneg (n : ℕ) : ℤ := Nat.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun m _ => Int.negSucc m) n
theorem zneg_eq (n : ℕ) : zneg n = -(n:ℤ) := by cases n <;> rfl
/-- `m - n`. -/
noncomputable def zsub (m n : ℕ) : ℤ :=
  Bool.rec (motive := fun _ => ℤ) (Int.negSucc (Nat.pred (Nat.sub n m))) (Int.ofNat (Nat.sub m n)) (Nat.ble n m)
theorem zsub_eq (m n : ℕ) : zsub m n = (m:ℤ)-n := by
  unfold zsub
  cases h : Nat.ble n m
  · have h₁ : m < n := by
      by_contra hc
      rw [Nat.ble_eq_true_of_le (Nat.le_of_not_lt hc)] at h
      exact Bool.noConfusion h
    show Int.negSucc (Nat.pred (n-m)) = _
    rw [Int.negSucc_eq]
    have h₂ : Nat.pred (n-m)+1 = n-m := Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt h₁)
    have h₃ : ((Nat.pred (n-m):ℕ):ℤ)+1 = ((n-m:ℕ):ℤ) := by exact_mod_cast h₂
    rw [h₃,Nat.cast_sub h₁.le]
    ring
  · exact Nat.cast_sub (Nat.le_of_ble_eq_true h)
noncomputable def add (x y : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.add m n)) (fun n => zsub m (Nat.succ n)) y)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => zsub n (Nat.succ m))
      (fun n => Int.negSucc (Nat.succ (Nat.add m n))) y) x
theorem add_eq (x y : ℤ) : add x y = x+y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => rfl
    | negSucc n =>
      show zsub m (n+1) = _
      rw [zsub_eq,Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
  | negSucc m =>
    cases y with
    | ofNat n =>
      show zsub n (m+1) = _
      rw [zsub_eq,Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
    | negSucc n => rfl
noncomputable def neg (x : ℤ) : ℤ := Int.rec (motive := fun _ => ℤ) (fun m => zneg m) (fun m => Int.ofNat (Nat.succ m)) x
theorem neg_eq (x : ℤ) : neg x = -x := by
  cases x with
  | ofNat m => exact zneg_eq m
  | negSucc m => rfl
noncomputable def sub (x y : ℤ) : ℤ := add x (neg y)
theorem sub_eq (x y : ℤ) : sub x y = x-y := by rw [sub,add_eq,neg_eq,sub_eq_add_neg]
noncomputable def mul (x y : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.mul m n)) (fun n => zneg (Nat.mul m (Nat.succ n))) y)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => zneg (Nat.mul (Nat.succ m) n))
      (fun n => Int.ofNat (Nat.mul (Nat.succ m) (Nat.succ n))) y) x
theorem mul_eq (x y : ℤ) : mul x y = x*y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => rfl
    | negSucc n =>
      show zneg (m*(n+1)) = _
      rw [zneg_eq,Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
  | negSucc m =>
    cases y with
    | ofNat n =>
      show zneg ((m+1)*n) = _
      rw [zneg_eq,Int.negSucc_eq]; push_cast; simp only [Int.ofNat_eq_coe]; ring
    | negSucc n => rfl
noncomputable def abs (x : ℤ) : ℕ := Int.rec (motive := fun _ => ℕ) (fun n => n) (fun n => Nat.succ n) x
theorem abs_eq (x : ℤ) : abs x = x.natAbs := by cases x <;> rfl
noncomputable def toN (x : ℤ) : ℕ := Int.rec (motive := fun _ => ℕ) (fun n => n) (fun _ => 0) x
theorem toN_eq (x : ℤ) : toN x = x.toNat := by cases x <;> rfl
noncomputable def shr (x : ℤ) (q : ℕ) : ℤ :=
  Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.shiftRight n q)) (fun n => Int.negSucc (Nat.shiftRight n q)) x
theorem shr_eq (x : ℤ) (q : ℕ) : shr x q = Int.shiftRight x q := by cases x <;> rfl
/-- `decide (x ≤ y)`. -/
noncomputable def le (x y : ℤ) : Bool :=
  Int.rec (motive := fun _ => Bool)
    (fun m => Int.rec (motive := fun _ => Bool) (fun n => Nat.ble m n) (fun _ => false) y)
    (fun m => Int.rec (motive := fun _ => Bool) (fun _ => true) (fun n => Nat.ble n m) y) x
theorem le_eq (x y : ℤ) : le x y = decide (x ≤ y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      show Nat.ble m n = _
      rw [Bool.eq_iff_iff,Nat.ble_eq,decide_eq_true_iff,Int.ofNat_eq_coe,Int.ofNat_eq_coe,Nat.cast_le]
    | negSucc n =>
      show false = _
      rw [eq_comm,decide_eq_false_iff_not,not_le]
      exact lt_of_lt_of_le (Int.negSucc_lt_zero n) (Int.natCast_nonneg m)
  | negSucc m =>
    cases y with
    | ofNat n =>
      show true = _
      rw [eq_comm,decide_eq_true_iff]
      exact le_of_lt (lt_of_lt_of_le (Int.negSucc_lt_zero m) (Int.natCast_nonneg n))
    | negSucc n =>
      show Nat.ble n m = _
      rw [Bool.eq_iff_iff,Nat.ble_eq,decide_eq_true_iff,Int.negSucc_eq,Int.negSucc_eq]
      omega
/-- `x / y` (rounding to `-∞` for positive `y`). -/
noncomputable def div (x y : ℤ) : ℤ :=
  Int.rec (motive := fun _ => ℤ)
    (fun m => Int.rec (motive := fun _ => ℤ) (fun n => Int.ofNat (Nat.div m n)) (fun n => zneg (Nat.div m (Nat.succ n))) y)
    (fun m => Int.rec (motive := fun _ => ℤ)
      (fun n => Nat.rec (motive := fun _ => ℤ) (Int.ofNat 0) (fun k _ => Int.negSucc (Nat.div m (Nat.succ k))) n)
      (fun n => Int.ofNat (Nat.succ (Nat.div m (Nat.succ n)))) y) x
theorem div_eq (x y : ℤ) : div x y = x/y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n => rfl
    | negSucc n =>
      show zneg (m/(n+1)) = _
      rw [zneg_eq]; rfl
  | negSucc m =>
    cases y with
    | ofNat n => cases n <;> rfl
    | negSucc n => rfl
noncomputable def ofN (n : ℕ) : ℤ := Int.ofNat n
theorem ofN_eq (n : ℕ) : ofN n = (n:ℤ) := rfl

/-! ### Natural operations in plain notation -/
theorem nadd (a b : ℕ) : Nat.add a b = a+b := rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a-b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a*b := rfl
theorem ndiv (a b : ℕ) : Nat.div a b = a/b := rfl
theorem nmod (a b : ℕ) : Nat.mod a b = a%b := rfl
theorem npow (a b : ℕ) : Nat.pow a b = a^b := rfl
theorem nshr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem nshl (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem nland (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem nsucc (a : ℕ) : Nat.succ a = a+1 := rfl
theorem iofn (a : ℕ) : Int.ofNat a = (a:ℤ) := rfl

/-! ### Values -/
noncomputable def mag (P : Q) : ℕ := Nat.add (Nat.add (abs P.a) (Nat.add P.w P.z)) P.r
theorem mag_eq (P : Q) : mag P = P.mag := by simp [mag,Q.mag,abs_eq]
noncomputable def dev (P : Q) : ℕ := Nat.add (Nat.add P.w P.z) P.r
theorem dev_eq (P : Q) : dev P = P.dev := rfl
noncomputable def qadd (P R : Q) : Q :=
  ⟨add P.a R.a,add P.b R.b,add P.c R.c,Nat.add P.w R.w,Nat.add P.z R.z,Nat.add P.r R.r⟩
theorem qadd_eq (P R : Q) : qadd P R = P.add R := by simp [qadd,Q.add,add_eq]
noncomputable def qneg (P : Q) : Q := ⟨neg P.a,neg P.b,neg P.c,P.w,P.z,P.r⟩
theorem qneg_eq (P : Q) : qneg P = P.neg := by simp [qneg,Q.neg,neg_eq]
noncomputable def qsub (P R : Q) : Q :=
  ⟨sub P.a R.a,sub P.b R.b,sub P.c R.c,Nat.add P.w R.w,Nat.add P.z R.z,Nat.add P.r R.r⟩
theorem qsub_eq (P R : Q) : qsub P R = P.sub R := by simp [qsub,Q.sub,sub_eq]
noncomputable def times (k : ℤ) (P : Q) : Q :=
  ⟨mul k P.a,mul k P.b,mul k P.c,Nat.mul (abs k) P.w,Nat.mul (abs k) P.z,Nat.mul (abs k) P.r⟩
theorem times_eq (k : ℤ) (P : Q) : times k P = P.times k := by simp [times,Q.times,mul_eq,abs_eq]
noncomputable def raw (P R : Q) : Q :=
  ⟨mul P.a R.a,add (mul P.a R.b) (mul R.a P.b),add (add (mul P.a R.c) (mul R.a P.c)) (mul P.b R.b),
    Nat.add (Nat.mul (abs P.a) R.w) (Nat.mul (abs R.a) P.w),
    Nat.add (Nat.add (Nat.mul (abs P.a) R.z) (Nat.mul (abs R.a) P.z)) (Nat.mul P.w R.w),
    Nat.add (Nat.add (Nat.add (Nat.mul P.r (mag R)) (Nat.mul (Nat.add (abs P.a) (Nat.add P.w P.z)) R.r))
      (Nat.mul P.w R.z)) (Nat.mul P.z (Nat.add R.w R.z))⟩
theorem raw_eq (P R : Q) : raw P R = P.raw R := by simp [raw,Q.raw,mul_eq,add_eq,abs_eq,mag_eq]
noncomputable def pad (P : Q) (e : ℕ) : Q := ⟨P.a,P.b,P.c,P.w,P.z,Nat.add P.r e⟩
theorem pad_eq (P : Q) (e : ℕ) : pad P e = P.pad e := rfl

section shape
variable (S : Shape)
noncomputable def raise (N : ℤ) : ℕ := toN (add N (Int.ofNat S.F.off))
/-- Sum of the absolute digits of `N`, from the raised value `u = N + off`. -/
noncomputable def sizeU (u : ℕ) : ℕ :=
  let p := Nat.land u (Nat.mul (Nat.land (Nat.shiftRight u S.F.k) S.F.one) S.F.low)
  Nat.add (Nat.mod p S.F.top) (Nat.mod (Nat.sub (Nat.add p S.F.off) u) S.F.top)
noncomputable def size (N : ℤ) : ℕ :=
  Int.rec (motive := fun _ => ℕ) (fun u => sizeU S u)
    (fun _ => Nat.add (Nat.mod (Nat.land 0 (Nat.mul (Nat.land (Nat.shiftRight 0 S.F.k) S.F.one) S.F.low)) S.F.top)
      (Nat.mod (abs N) S.F.top)) (add N (Int.ofNat S.F.off))
theorem size_of {N : ℤ} {u : ℕ} (h : N + S.F.off = u) : size S N = sizeU S u := by
  have h₁ : add N (Int.ofNat S.F.off) = Int.ofNat u := by rw [add_eq]; exact h
  rw [size,h₁]
theorem size_eq (N : ℤ) : size S N = S.F.size N := by
  unfold Fmt.size Fmt.pos Fmt.raise
  rcases le_or_gt 0 (N + S.F.off) with h | h
  · obtain ⟨u,hu⟩ := Int.eq_ofNat_of_zero_le h
    rw [size_of S hu,hu,Int.toNat_natCast]
    simp only [sizeU,nadd,nsub,nmul,nland,nshr,nmod]
    congr 2
    have h₂ : (((u &&& (u >>> S.F.k &&& S.F.one) * S.F.low : ℕ):ℤ) - N) =
        (((u &&& (u >>> S.F.k &&& S.F.one) * S.F.low) + S.F.off : ℕ):ℤ) - (u:ℤ) := by
      push_cast
      linarith
    rw [h₂,Int.toNat_sub]
  · have h₁ : add N (Int.ofNat S.F.off) = Int.negSucc (Int.toNat (-(N + S.F.off)) - 1) := by
      rw [add_eq]
      have : 0 < -(N + S.F.off) := by linarith
      have h₃ : ((Int.toNat (-(N + S.F.off)) - 1 : ℕ):ℤ) = -(N + S.F.off) - 1 := by
        rw [Nat.cast_sub (by omega),Int.toNat_of_nonneg this.le]
        rfl
      rw [Int.negSucc_eq,h₃]
      simp
    have h₂ : (N + S.F.off).toNat = 0 := Int.toNat_of_nonpos h.le
    rw [size,h₁,h₂]
    simp only [nadd,nmul,nland,nshr,nmod,abs_eq]
    congr 2
    have h₃ : N < 0 := by have := Int.natCast_nonneg S.F.off; linarith
    simp only [Nat.zero_shiftRight,Nat.zero_and,Nat.cast_zero,zero_sub]
    omega
noncomputable def cut (q : ℕ) (N : ℤ) : ℤ :=
  zsub (Nat.land (Nat.shiftRight (raise S N) q) (Nat.mul S.F.one (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ S.F.k) q)) 1)))
    (Nat.mul S.F.one (Nat.pow 2 (Nat.sub S.F.k q)))
theorem cut_eq (q : ℕ) (N : ℤ) : cut S q N = S.F.cut q N := by
  simp [cut,Fmt.cut,Fmt.raise,raise,toN_eq,add_eq,zsub_eq]
noncomputable def downA (q : ℕ) (P : Q) : Q :=
  Bool.rec (motive := fun _ => Q) ⟨Int.ofNat 0,Int.ofNat 0,Int.ofNat 0,0,0,Nat.succ (Nat.shiftRight (mag P) q)⟩
    (⟨shr P.a q,cut S q P.b,cut S q P.c,size S (cut S q P.b),size S (cut S q P.c),
      Nat.add (Nat.shiftRight P.r q) S.pad⟩) (Bool.and (Nat.blt P.w S.lim) (Nat.blt P.z S.lim))
theorem downA_eq (q : ℕ) (P : Q) : downA S q P = S.down q P := by
  unfold downA Shape.down
  cases Nat.blt P.w S.lim && Nat.blt P.z S.lim
  · simp [mag_eq]
  · simp [shr_eq,cut_eq,size_eq]
/-- The digits after the cut, raised by `2^(k-q)`. -/
noncomputable def cutN (q : ℕ) (N : ℤ) : ℕ :=
  Nat.land (Nat.shiftRight (raise S N) q) (Nat.mul S.F.one (Nat.sub (Nat.pow 2 (Nat.sub (Nat.succ S.F.k) q)) 1))
noncomputable def offq (q : ℕ) : ℕ := Nat.mul S.F.one (Nat.pow 2 (Nat.sub S.F.k q))
theorem cut_N (q : ℕ) (N : ℤ) : cut S q N = zsub (cutN S q N) (offq S q) := rfl
/-- The same as `downA` when `offq ≤ off`: the norms are read from the raised digits directly. -/
noncomputable def downB (q : ℕ) (P : Q) : Q :=
  Bool.rec (motive := fun _ => Q) ⟨Int.ofNat 0,Int.ofNat 0,Int.ofNat 0,0,0,Nat.succ (Nat.shiftRight (mag P) q)⟩
    (⟨shr P.a q,zsub (cutN S q P.b) (offq S q),zsub (cutN S q P.c) (offq S q),
      sizeU S (Nat.add (cutN S q P.b) (Nat.sub S.F.off (offq S q))),
      sizeU S (Nat.add (cutN S q P.c) (Nat.sub S.F.off (offq S q))),
      Nat.add (Nat.shiftRight P.r q) S.pad⟩) (Bool.and (Nat.blt P.w S.lim) (Nat.blt P.z S.lim))
theorem size_cut {q : ℕ} (h : offq S q ≤ S.F.off) (N : ℤ) :
    size S (cut S q N) = sizeU S (Nat.add (cutN S q N) (Nat.sub S.F.off (offq S q))) := by
  refine size_of S ?_
  rw [cut_N,zsub_eq,nadd,nsub]
  push_cast [Nat.cast_sub h]
  ring
theorem downB_eq {q : ℕ} (h : offq S q ≤ S.F.off) (P : Q) : downB S q P = downA S q P := by
  unfold downB downA
  rw [size_cut S h,size_cut S h]
  rfl
noncomputable def down (q : ℕ) (P : Q) : Q :=
  Bool.rec (motive := fun _ => Q) (downA S q P) (downB S q P) (Nat.ble (offq S q) S.F.off)
theorem down_eq (q : ℕ) (P : Q) : down S q P = S.down q P := by
  unfold down
  cases h : Nat.ble (offq S q) S.F.off
  · exact downA_eq S q P
  · exact (downB_eq S (Nat.le_of_ble_eq_true h) P).trans (downA_eq S q P)
noncomputable def tidy (P : Q) : Q :=
  Bool.rec (motive := fun _ => Q) P ⟨P.a,P.b,P.c,size S P.b,size S P.c,P.r⟩
    (Bool.and (Nat.blt P.w S.lim) (Nat.blt P.z S.lim))
theorem tidy_eq (P : Q) : tidy S P = S.tidy P := by
  unfold tidy Shape.tidy
  cases Nat.blt P.w S.lim && Nat.blt P.z S.lim
  · rfl
  · simp [size_eq]
noncomputable def qmul (P R : Q) : Q := down S S.s (raw P R)
theorem qmul_eq (P R : Q) : qmul S P R = S.mul P R := by rw [qmul,raw_eq,down_eq]; rfl
noncomputable def scale (k : ℤ) (q : ℕ) (P : Q) : Q := down S q (times k P)
theorem scale_eq (k : ℤ) (q : ℕ) (P : Q) : scale S k q P = S.scale k q P := by
  rw [scale,times_eq,down_eq]; rfl
end shape
end FR
end W19
end
