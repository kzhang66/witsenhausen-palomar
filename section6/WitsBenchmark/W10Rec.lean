/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E19SiteFam_T
public import WitsBenchmark.W19FastF_T

@[expose] public section

/-! **The recorded rows of a window in one pass.** `recTest` runs through all sites for each pair of columns. Here one pass over the sites
accumulates the sums of all pairs (`m u_j` and the deviations per cell, the squares over all sites), with every integer forced, and the
three inequalities of each pair are tested at the end. `recAll_ok` gives back `recTest` for every row. -/
namespace W10
open W19 W19.Cube
open W19.Rec (Site zeroSite atD sumIdx mixI devI sqI)
set_option autoImplicit false
set_option Elab.async false
local notation "PanelM" => Wits.Gaussian.V14.MovingPanels.Panel
local notation "Dm" => Wits.Gaussian.V14.MovingPanels.D

/-! ### Lists of integers, kernel form and plain form -/
noncomputable def hdZ (A : List ℤ) : ℤ := List.rec (motive := fun _ => ℤ) 0 (fun a _ _ => a) A
noncomputable def tlZ {β : Type} (A : List β) : List β := List.rec (motive := fun _ => List β) [] (fun _ t _ => t) A
noncomputable def hdL (A : List (List ℤ)) : List ℤ := List.rec (motive := fun _ => List ℤ) [] (fun a _ _ => a) A
theorem hdZ_eq (A : List ℤ) : hdZ A = A.getD 0 0 := by cases A <;> rfl
theorem hdL_eq (A : List (List ℤ)) : hdL A = A.getD 0 [] := by cases A <;> rfl
theorem tlZ_get {β : Type} (A : List β) (d : β) (i : ℕ) : (tlZ A).getD i d = A.getD (i+1) d := by cases A <;> rfl

/-- `A + m*u`. -/
noncomputable def axK {α : Type} (m : ℤ) (u : List ℤ) : List ℤ → (List ℤ → α) → α :=
  List.rec (motive := fun _ => List ℤ → (List ℤ → α) → α) (fun A k => k A)
    (fun x _ ih A k => sZ (addZ (hdZ A) (mulZ m x)) fun a => ih (tlZ A) fun t => k (a::t)) u
noncomputable def axL (m : ℤ) : List ℤ → List ℤ → List ℤ
  | [],A => A
  | x::u,A => (hdZ A+m*x)::axL m u (tlZ A)
theorem axK_eq {α : Type} (m : ℤ) : ∀ (u A : List ℤ) (k : List ℤ → α), axK m u A k = k (axL m u A)
  | [],_,_ => rfl
  | x::u,A,k => by
    show sZ (addZ (hdZ A) (mulZ m x)) (fun a => axK m u (tlZ A) fun t => k (a::t)) = _
    rw [sZ_eq,axK_eq m u,addZ_eq,mulZ_eq]
    rfl
theorem axL_get (m : ℤ) : ∀ (u A : List ℤ) (j : ℕ), (axL m u A).getD j 0 = A.getD j 0+m*u.getD j 0
  | [],A,j => by simp [axL]
  | x::u,A,0 => by simp [axL,hdZ_eq]
  | x::u,A,j+1 => by
    show (axL m u (tlZ A)).getD j 0 = _
    rw [axL_get m u,tlZ_get]
    rfl

/-- `|u| + r`. -/
noncomputable def heK {α : Type} (u : List ℤ) : List ℤ → (List ℤ → α) → α :=
  List.rec (motive := fun _ => List ℤ → (List ℤ → α) → α) (fun r k => k r)
    (fun x _ ih r k => sZ (addZ (Int.ofNat (absN x)) (hdZ r)) fun a => ih (tlZ r) fun t => k (a::t)) u
noncomputable def heL : List ℤ → List ℤ → List ℤ
  | [],r => r
  | x::u,r => (|x|+hdZ r)::heL u (tlZ r)
theorem heK_eq {α : Type} : ∀ (u r : List ℤ) (k : List ℤ → α), heK u r k = k (heL u r)
  | [],_,_ => rfl
  | x::u,r,k => by
    show sZ (addZ (Int.ofNat (absN x)) (hdZ r)) (fun a => heK u (tlZ r) fun t => k (a::t)) = _
    rw [sZ_eq,heK_eq u,addZ_eq,absN_eq]
    have h : Int.ofNat x.natAbs = |x| := (Int.abs_eq_natAbs x).symm
    rw [h]
    rfl
theorem heL_get : ∀ (u r : List ℤ) (j : ℕ), (heL u r).getD j 0 = |u.getD j 0|+r.getD j 0
  | [],r,j => by simp [heL]
  | x::u,r,0 => by simp [heL,hdZ_eq]
  | x::u,r,j+1 => by
    show (heL u (tlZ r)).getD j 0 = _
    rw [heL_get u,tlZ_get]
    rfl

/-- Row `i` gets `w h_i (h_i, h_{i+1}, ...)`. -/
noncomputable def sqK {α : Type} (w : ℤ) (h : List ℤ) : List (List ℤ) → (List (List ℤ) → α) → α :=
  List.rec (motive := fun _ => List (List ℤ) → (List (List ℤ) → α) → α) (fun S k => k S)
    (fun x l ih S k => sZ (mulZ w x) fun c => axK c (x::l) (hdL S) fun r => ih (tlZ S) fun t => k (r::t)) h
noncomputable def sqL (w : ℤ) : List ℤ → List (List ℤ) → List (List ℤ)
  | [],S => S
  | x::l,S => axL (w*x) (x::l) (hdL S)::sqL w l (tlZ S)
theorem sqK_eq {α : Type} (w : ℤ) : ∀ (h : List ℤ) (S : List (List ℤ)) (k : List (List ℤ) → α), sqK w h S k = k (sqL w h S)
  | [],_,_ => rfl
  | x::l,S,k => by
    show sZ (mulZ w x) (fun c => axK c (x::l) (hdL S) fun r => sqK w l (tlZ S) fun t => k (r::t)) = _
    rw [sZ_eq,axK_eq,sqK_eq w l,mulZ_eq]
    rfl
theorem sqL_get (w : ℤ) : ∀ (h : List ℤ) (S : List (List ℤ)) (i j : ℕ),
    ((sqL w h S).getD i []).getD j 0 = (S.getD i []).getD j 0+w*h.getD i 0*h.getD (i+j) 0
  | [],S,i,j => by simp [sqL]
  | x::l,S,0,j => by
    show (axL (w*x) (x::l) (hdL S)).getD j 0 = _
    rw [axL_get,hdL_eq,Nat.zero_add]
    rfl
  | x::l,S,i+1,j => by
    show ((sqL w l (tlZ S)).getD i []).getD j 0 = _
    rw [sqL_get w l,tlZ_get,show i+1+j = (i+j)+1 by omega]
    rfl

/-- Row `i` gets `g i * A`. -/
noncomputable def rowK {α : Type} (g : ℕ → ℤ) (A : List ℤ) (n : ℕ) : ℕ → List (List ℤ) → (List (List ℤ) → α) → α :=
  Nat.rec (motive := fun _ => ℕ → List (List ℤ) → (List (List ℤ) → α) → α) (fun _ _ k => k [])
    (fun _ ih i M k => sZ (g i) fun c => axK c A (hdL M) fun r => ih (Nat.succ i) (tlZ M) fun t => k (r::t)) n
noncomputable def rowL (g : ℕ → ℤ) (A : List ℤ) : ℕ → ℕ → List (List ℤ) → List (List ℤ)
  | 0,_,_ => []
  | n+1,i,M => axL (g i) A (hdL M)::rowL g A n (i+1) (tlZ M)
theorem rowK_eq {α : Type} (g : ℕ → ℤ) (A : List ℤ) : ∀ (n i : ℕ) (M : List (List ℤ)) (k : List (List ℤ) → α),
    rowK g A n i M k = k (rowL g A n i M)
  | 0,_,_,_ => rfl
  | n+1,i,M,k => by
    show sZ (g i) (fun c => axK c A (hdL M) fun r => rowK g A n (Nat.succ i) (tlZ M) fun t => k (r::t)) = _
    rw [sZ_eq,axK_eq,rowK_eq g A n]
    rfl
theorem rowL_get (g : ℕ → ℤ) (A : List ℤ) : ∀ (n i₀ : ℕ) (M : List (List ℤ)) (i j : ℕ), i < n →
    ((rowL g A n i₀ M).getD i []).getD j 0 = (M.getD i []).getD j 0+g (i₀+i)*A.getD j 0
  | 0,_,_,i,_,h => absurd h (Nat.not_lt_zero i)
  | n+1,i₀,M,0,j,_ => by
    show (axL (g i₀) A (hdL M)).getD j 0 = _
    rw [axL_get,hdL_eq]
    rfl
  | n+1,i₀,M,i+1,j,h => by
    show ((rowL g A n (i₀+1) (tlZ M)).getD i []).getD j 0 = _
    rw [rowL_get g A n (i₀+1) _ i j (by omega),tlZ_get,show i₀+1+i = i₀+(i+1) by omega]

/-! ### The sites of one cell -/
noncomputable def cellK {α : Type} (l : List Site) : List ℤ → List ℤ → List (List ℤ) → (List ℤ → List ℤ → List (List ℤ) → α) → α :=
  List.rec (motive := fun _ => List ℤ → List ℤ → List (List ℤ) → (List ℤ → List ℤ → List (List ℤ) → α) → α) (fun A B S k => k A B S)
    (fun s _ ih A B S k => Site.rec (motive := fun _ => α) (fun m d u r => sZ m fun m => sZ d fun d => heK u r fun h =>
      axK m u A fun A => axK d h B fun B => axK m r B fun B => sZ (addZ m d) fun w => sqK w h S fun S => ih A B S k) s) l
noncomputable def cellA : List Site → List ℤ → List ℤ
  | [],A => A
  | s::l,A => cellA l (axL s.m s.u A)
noncomputable def cellB : List Site → List ℤ → List ℤ
  | [],B => B
  | s::l,B => cellB l (axL s.m s.ρ (axL s.d (heL s.u s.ρ) B))
noncomputable def cellS : List Site → List (List ℤ) → List (List ℤ)
  | [],S => S
  | s::l,S => cellS l (sqL (s.m+s.d) (heL s.u s.ρ) S)
theorem cellK_eq {α : Type} : ∀ (l : List Site) (A B : List ℤ) (S : List (List ℤ)) (k : List ℤ → List ℤ → List (List ℤ) → α),
    cellK l A B S k = k (cellA l A) (cellB l B) (cellS l S)
  | [],_,_,_,_ => rfl
  | ⟨m,d,u,r⟩::l,A,B,S,k => by
    show sZ m (fun m => sZ d fun d => heK u r fun h => axK m u A fun A => axK d h B fun B => axK m r B fun B =>
      sZ (addZ m d) fun w => sqK w h S fun S => cellK l A B S k) = _
    simp only [sZ_eq,heK_eq,axK_eq,sqK_eq,addZ_eq]
    exact cellK_eq l _ _ _ k
theorem cellA_get (j : ℕ) : ∀ (l : List Site) (A : List ℤ),
    (cellA l A).getD j 0 = A.getD j 0+(l.map fun s => s.m*atD s.u j).sum
  | [],A => by simp [cellA]
  | s::l,A => by
    rw [cellA,cellA_get j l,axL_get,List.map_cons,List.sum_cons]
    unfold atD
    ring
theorem cellB_get (j : ℕ) : ∀ (l : List Site) (B : List ℤ),
    (cellB l B).getD j 0 = B.getD j 0+(l.map fun s => s.m*atD s.ρ j+s.d*(|atD s.u j|+atD s.ρ j)).sum
  | [],B => by simp [cellB]
  | s::l,B => by
    rw [cellB,cellB_get j l,axL_get,axL_get,heL_get,List.map_cons,List.sum_cons]
    unfold atD
    ring
theorem cellS_get (i j : ℕ) : ∀ (l : List Site) (S : List (List ℤ)), ((cellS l S).getD i []).getD j 0 = (S.getD i []).getD j 0+
    (l.map fun s => (s.m+s.d)*(|atD s.u i|+atD s.ρ i)*(|atD s.u (i+j)|+atD s.ρ (i+j))).sum
  | [],S => by simp [cellS]
  | s::l,S => by
    rw [cellS,cellS_get i j l,sqL_get,heL_get,heL_get,List.map_cons,List.sum_cons]
    unfold atD
    ring

/-! ### All cells -/
/-- The three tables of sums of the cells `0 .. N-1`. -/
noncomputable def allK {α : Type} (n : ℕ) (L : ℕ → ℕ → ℤ) (Z : ℕ → List Site) (N : ℕ) :
    (List (List ℤ) → List (List ℤ) → List (List ℤ) → α) → α :=
  Nat.rec (motive := fun _ => (List (List ℤ) → List (List ℤ) → List (List ℤ) → α) → α) (fun k => k [] [] [])
    (fun c ih k => ih fun M D S => cellK (Z c) [] [] S fun A B S => rowK (L c) A n 0 M fun M =>
      rowK (fun i => Int.ofNat (absN (L c i))) B n 0 D fun D => k M D S) N
noncomputable def allM (n : ℕ) (L : ℕ → ℕ → ℤ) (Z : ℕ → List Site) : ℕ → List (List ℤ)
  | 0 => []
  | c+1 => rowL (L c) (cellA (Z c) []) n 0 (allM n L Z c)
noncomputable def allD (n : ℕ) (L : ℕ → ℕ → ℤ) (Z : ℕ → List Site) : ℕ → List (List ℤ)
  | 0 => []
  | c+1 => rowL (fun i => |L c i|) (cellB (Z c) []) n 0 (allD n L Z c)
noncomputable def allS (Z : ℕ → List Site) : ℕ → List (List ℤ)
  | 0 => []
  | c+1 => cellS (Z c) (allS Z c)
theorem allK_eq {α : Type} (n : ℕ) (L : ℕ → ℕ → ℤ) (Z : ℕ → List Site) : ∀ (N : ℕ)
    (k : List (List ℤ) → List (List ℤ) → List (List ℤ) → α), allK n L Z N k = k (allM n L Z N) (allD n L Z N) (allS Z N)
  | 0,_ => rfl
  | c+1,k => by
    show allK n L Z c (fun M D S => cellK (Z c) [] [] S fun A B S => rowK (L c) A n 0 M fun M =>
      rowK (fun i => Int.ofNat (absN (L c i))) B n 0 D fun D => k M D S) = _
    have h : (fun i => Int.ofNat (absN (L c i))) = fun i => |L c i| := funext fun i => by
      rw [absN_eq]
      exact (Int.abs_eq_natAbs _).symm
    rw [allK_eq n L Z c,cellK_eq,rowK_eq,rowK_eq,h]
    rfl

theorem sumIdx_append (F : ℕ → Site → ℤ) : ∀ (l l' : List Site) (k : ℕ),
    sumIdx F k (l++l') = sumIdx F k l+sumIdx F (k+l.length) l'
  | [],l',k => by simp [sumIdx]
  | s::l,l',k => by
    rw [List.cons_append,sumIdx,sumIdx_append F l,sumIdx,List.length_cons,show k+1+l.length = k+(l.length+1) by omega]
    ring
theorem sumIdx_block {F : ℕ → Site → ℤ} {f : Site → ℤ} {g : ℤ} : ∀ (l : List Site) (k : ℕ),
    (∀ i < l.length, ∀ s, F (k+i) s = g*f s) → sumIdx F k l = g*(l.map f).sum
  | [],k,_ => by simp [sumIdx]
  | s::l,k,h => by
    rw [sumIdx,sumIdx_block l (k+1) fun i hi s => by
      rw [show k+1+i = k+(i+1) by omega]; exact h (i+1) (Nat.succ_lt_succ hi) s]
    have := h 0 (Nat.succ_pos _) s
    rw [Nat.add_zero] at this
    rw [this,List.map_cons,List.sum_cons]
    ring
theorem allRows_succ (Z : ℕ → List Site) (N : ℕ) : allRows Z (N+1) = allRows Z N++Z N := by
  unfold allRows
  rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]

variable {n : ℕ} {L : ℕ → ℕ → ℤ} {Z : ℕ → List Site}
theorem allM_get {i : ℕ} (hi : i < n) (j : ℕ) : ∀ N : ℕ, (∀ c < N, (Z c).length = 48) →
    ((allM n L Z N).getD i []).getD j 0 = mixI L (allRows Z N) i j
  | 0,_ => rfl
  | N+1,h => by
    have hl := (allRows_ok (N:=N) fun c hc => h c (by omega)).1
    rw [allM,rowL_get _ _ _ _ _ _ _ hi,allM_get hi j N fun c hc => h c (by omega),cellA_get,allRows_succ]
    unfold mixI
    rw [sumIdx_append,hl,sumIdx_block (f:=fun s => s.m*atD s.u j) (g:=L N i) (Z N) (0+N*48) fun k hk s => by
      rw [h N (by omega)] at hk
      rw [show (0+N*48+k)/48 = N by omega]
      ring]
    simp
theorem allD_get {i : ℕ} (hi : i < n) (j : ℕ) : ∀ N : ℕ, (∀ c < N, (Z c).length = 48) →
    ((allD n L Z N).getD i []).getD j 0 = devI L (allRows Z N) i j
  | 0,_ => rfl
  | N+1,h => by
    have hl := (allRows_ok (N:=N) fun c hc => h c (by omega)).1
    rw [allD,rowL_get _ _ _ _ _ _ _ hi,allD_get hi j N fun c hc => h c (by omega),cellB_get,allRows_succ]
    unfold devI
    rw [sumIdx_append,hl,sumIdx_block (f:=fun s => s.m*atD s.ρ j+s.d*(|atD s.u j|+atD s.ρ j)) (g:=|L N i|) (Z N) (0+N*48) fun k hk s => by
      rw [h N (by omega)] at hk
      rw [show (0+N*48+k)/48 = N by omega]]
    simp
theorem allS_get (i j : ℕ) : ∀ N : ℕ, (∀ c < N, (Z c).length = 48) →
    ((allS Z N).getD i []).getD j 0 = sqI (allRows Z N) i (i+j)
  | 0,_ => rfl
  | N+1,h => by
    have hl := (allRows_ok (N:=N) fun c hc => h c (by omega)).1
    rw [allS,cellS_get,allS_get i j N fun c hc => h c (by omega),allRows_succ]
    unfold sqI
    rw [sumIdx_append,Nat.zero_add,hl,sumIdx_block (f:=fun s => (s.m+s.d)*(|atD s.u i|+atD s.ρ i)*(|atD s.u (i+j)|+atD s.ρ (i+j))) (g:=1) (Z N) (N*48)
      fun k _ s => by ring,one_mul]
theorem sqI_symm (l : List Site) (i j : ℕ) : sqI l i j = sqI l j i := by
  unfold sqI
  congr 1
  funext _ s
  ring

/-! ### The test -/
/-- `Rec60.pairOK` with the sums as arguments. -/
def pairF (P : PanelM) (lam : ℕ → ℤ) (RL : ℕ → ℕ → ℤ) (i j : ℕ) (MI DI SI : ℤ) : Bool :=
  let sg := Wits.Gaussian.V14.MovingPanels.signed P i j
  let rd := Wits.Gaussian.V14.MovingPanels.rad P i j
  decide ((sg-rd)*2^96*lam i ≤ (MI-DI)*Dm+(if i = j then RL i j else -RL i j)*2^60*lam i*Dm) &&
  (decide (i = j) || decide ((MI+DI)*Dm+RL i j*2^60*lam i*Dm ≤ (sg+rd)*2^96*lam i)) &&
  decide (SI*Dm ≤ Wits.Gaussian.V14.MovingPanels.gram P i j*2^132)
/-- **All rows of the own panel in one pass** over the records of the cells `0 .. N-1`. -/
noncomputable def recAll (P : PanelM) (n : ℕ) (L : ℕ → ℕ → ℤ) (lam : ℕ → ℕ) (RL : ℕ → ℕ → ℤ) (Z : ℕ → List Site) (N : ℕ) : Bool :=
  allK n L Z N fun M D S => (List.range n).all fun i => (List.range n).all fun j =>
    pairF P (fun c => (lam c:ℤ)) RL i j (getL 0 (getL [] M i) j) (getL 0 (getL [] D i) j)
      (getL 0 (getL [] S (min i j)) (max i j-min i j))
theorem recAll_ok {P : PanelM} {lam : ℕ → ℕ} {RL : ℕ → ℕ → ℤ} {N : ℕ} (h : recAll P n L lam RL Z N = true)
    (hZ : ∀ c < N, (Z c).length = 48) : ∀ i < n, recTest P n L lam RL (allRows Z N) i = true := by
  intro i hi
  unfold recAll at h
  rw [allK_eq,List.all_eq_true] at h
  have h₁ := h i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at h₁
  unfold recTest
  rw [List.all_eq_true]
  intro j hj
  have h₂ := h₁ j hj
  rw [getL_eq,getL_eq,getL_eq,getL_eq,getL_eq,getL_eq,allM_get hi j N hZ,allD_get hi j N hZ,allS_get _ _ N hZ,
    show min i j+(max i j-min i j) = max i j by omega] at h₂
  have e : sqI (allRows Z N) (min i j) (max i j) = sqI (allRows Z N) i j := by
    rcases le_total i j with hij | hij
    · rw [min_eq_left hij,max_eq_right hij]
    · rw [min_eq_right hij,max_eq_left hij,sqI_symm]
  rw [e] at h₂
  exact h₂
end W10
