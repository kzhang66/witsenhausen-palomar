/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W10Rec

@[expose] public section

/-! **The recorded rows in parts.** The one pass test `recAll` is a single evaluation of about fifty thousand steps, which exhausts the step limit
of a second kernel. Here the sums of each cell are stored and tested alone (`cellSum`), and `recSum` runs over the stored sums only. -/
namespace W10
open W19 W19.Cube
open W19.Rec (Site atD)
set_option autoImplicit false
set_option Elab.async false
local notation "PanelM" => Wits.Gaussian.V14.MovingPanels.Panel

/-- The stored sums of one cell are those of its records. -/
noncomputable def cellSum (l : List Site) (A B : List ℤ) (S : List (List ℤ)) : Bool :=
  cellK l [] [] [] fun A' B' S' => decide (A' = A) && (decide (B' = B) && decide (S' = S))
theorem cellSum_ok {l : List Site} {A B : List ℤ} {S : List (List ℤ)} (h : cellSum l A B S = true) :
    cellA l [] = A ∧ cellB l [] = B ∧ cellS l [] = S := by
  unfold cellSum at h
  rw [cellK_eq] at h
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using h

/-- Row by row sum of two tables. -/
noncomputable def adK {α : Type} (T : List (List ℤ)) : List (List ℤ) → (List (List ℤ) → α) → α :=
  List.rec (motive := fun _ => List (List ℤ) → (List (List ℤ) → α) → α) (fun S k => k S)
    (fun x _ ih S k => axK 1 x (hdL S) fun r => ih (tlZ S) fun t => k (r::t)) T
noncomputable def adL : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [],S => S
  | x::T,S => axL 1 x (hdL S)::adL T (tlZ S)
theorem adK_eq {α : Type} : ∀ (T S : List (List ℤ)) (k : List (List ℤ) → α), adK T S k = k (adL T S)
  | [],_,_ => rfl
  | x::T,S,k => by
    show axK 1 x (hdL S) (fun r => adK T (tlZ S) fun t => k (r::t)) = _
    rw [axK_eq,adK_eq T]
    rfl
theorem adL_get : ∀ (T S : List (List ℤ)) (i j : ℕ),
    ((adL T S).getD i []).getD j 0 = (S.getD i []).getD j 0+(T.getD i []).getD j 0
  | [],S,i,j => by simp [adL]
  | x::T,S,0,j => by
    show (axL 1 x (hdL S)).getD j 0 = _
    rw [axL_get,hdL_eq,one_mul]
    rfl
  | x::T,S,i+1,j => by
    show ((adL T (tlZ S)).getD i []).getD j 0 = _
    rw [adL_get T,tlZ_get]
    rfl

noncomputable def sumK {α : Type} (n : ℕ) (L : ℕ → ℕ → ℤ) (A B : ℕ → List ℤ) (T : ℕ → List (List ℤ)) (N : ℕ) :
    (List (List ℤ) → List (List ℤ) → List (List ℤ) → α) → α :=
  Nat.rec (motive := fun _ => (List (List ℤ) → List (List ℤ) → List (List ℤ) → α) → α) (fun k => k [] [] [])
    (fun c ih k => ih fun M D S => adK (T c) S fun S => rowK (L c) (A c) n 0 M fun M =>
      rowK (fun i => Int.ofNat (absN (L c i))) (B c) n 0 D fun D => k M D S) N
noncomputable def sumS (T : ℕ → List (List ℤ)) : ℕ → List (List ℤ)
  | 0 => []
  | c+1 => adL (T c) (sumS T c)
theorem sumK_eq {α : Type} (n : ℕ) (L : ℕ → ℕ → ℤ) (Z : ℕ → List Site) (A B : ℕ → List ℤ) (T : ℕ → List (List ℤ)) : ∀ (N : ℕ),
    (∀ c < N, cellA (Z c) [] = A c ∧ cellB (Z c) [] = B c ∧ cellS (Z c) [] = T c) →
    ∀ k : List (List ℤ) → List (List ℤ) → List (List ℤ) → α, sumK n L A B T N k = k (allM n L Z N) (allD n L Z N) (sumS T N)
  | 0,_,_ => rfl
  | c+1,hc,k => by
    show sumK n L A B T c (fun M D S => adK (T c) S fun S => rowK (L c) (A c) n 0 M fun M =>
      rowK (fun i => Int.ofNat (absN (L c i))) (B c) n 0 D fun D => k M D S) = _
    have h : (fun i => Int.ofNat (absN (L c i))) = fun i => |L c i| := funext fun i => by
      rw [absN_eq]
      exact (Int.abs_eq_natAbs _).symm
    rw [sumK_eq n L Z A B T c fun d hd => hc d (by omega),adK_eq,rowK_eq,rowK_eq,h,← (hc c (by omega)).1,← (hc c (by omega)).2.1]
    rfl
theorem sumS_get {Z : ℕ → List Site} {T : ℕ → List (List ℤ)} (i j : ℕ) : ∀ N : ℕ, (∀ c < N, cellS (Z c) [] = T c) →
    ((sumS T N).getD i []).getD j 0 = ((allS Z N).getD i []).getD j 0
  | 0,_ => rfl
  | N+1,h => by
    rw [sumS,allS,adL_get,cellS_get,sumS_get i j N fun c hc => h c (by omega),← h N (by omega),cellS_get]
    simp

/-- The three inequalities of all pairs from the stored sums. -/
noncomputable def recSum (P : PanelM) (n : ℕ) (L : ℕ → ℕ → ℤ) (lam : ℕ → ℕ) (RL : ℕ → ℕ → ℤ) (A B : ℕ → List ℤ) (T : ℕ → List (List ℤ))
    (N : ℕ) : Bool :=
  sumK n L A B T N fun M D S => (List.range n).all fun i => (List.range n).all fun j =>
    pairF P (fun c => (lam c:ℤ)) RL i j (getL 0 (getL [] M i) j) (getL 0 (getL [] D i) j)
      (getL 0 (getL [] S (min i j)) (max i j-min i j))
/-- **The tests in parts give the one pass test.** -/
theorem recSum_ok {P : PanelM} {n : ℕ} {L : ℕ → ℕ → ℤ} {lam : ℕ → ℕ} {RL : ℕ → ℕ → ℤ} {Z : ℕ → List Site} {A B : ℕ → List ℤ}
    {T : ℕ → List (List ℤ)} {N : ℕ} (h : recSum P n L lam RL A B T N = true)
    (hc : ∀ c < N, cellSum (Z c) (A c) (B c) (T c) = true) : recAll P n L lam RL Z N = true := by
  have hs := fun c hN => cellSum_ok (hc c hN)
  unfold recSum at h
  rw [sumK_eq n L Z A B T N hs] at h
  unfold recAll
  rw [allK_eq]
  simp only [getL_eq] at h ⊢
  simpa only [sumS_get _ _ N fun c hN => (hs c hN).2.2] using h
end W10
