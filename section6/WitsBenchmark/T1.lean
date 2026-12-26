/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PanStatements
public import WitsBenchmark.B2

@[expose] public section

/-! Lane B: the Gaussian table (Layer 1). -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
noncomputable section
namespace PanPlan
open Finset
open Pan (pf Gd)

/-! ### `fL`, `revL`, `table`, as lists -/
theorem fL_eq {β : Type} (z : β) (l : List ℕ) (k : List ℕ → β) : Pan.fL z l k = k l := by
  have h₂ : ∀ (r acc : List ℕ) (k : List ℕ → β), List.rec (motive := fun _ => List ℕ → (List ℕ → β) → β) (fun acc k => k acc)
      (fun a _ ih acc k => Pan.fc a fun a => ih (a::acc) k) r acc k = k (r.reverse++acc) := by
    intro r; induction r with
    | nil => intro acc k; rfl
    | cons a r ih => intro acc k; show Pan.fc a _ = _; rw [Pan.fc_eq,ih]; simp
  have h₁ : ∀ (l acc : List ℕ) (k : List ℕ → β), List.rec (motive := fun _ => List ℕ → (List ℕ → β) → β) (fun acc k => k acc)
      (fun a _ ih acc k => ih (a::acc) k) l acc k = k (l.reverse++acc) := by
    intro l; induction l with
    | nil => intro acc k; rfl
    | cons a l ih => intro acc k; exact (ih (a::acc) k).trans (by simp)
  exact (h₁ l [] _).trans ((h₂ _ [] k).trans (by simp))
theorem revL_eq {α : Type} : ∀ (l acc : List α), Pan.revL l acc = l.reverse++acc
  | [], _ => rfl
  | a::l, acc => (revL_eq l (a::acc)).trans (by simp)
/-- one step of the table: product with coefficients above 23 dropped, digits rounded down -/
def mpv (U V : ℕ) : ℕ := (U*V&&&Pan.MP)>>>104
def rowJ (J q2 : ℕ) : ℕ → ℕ
  | 0 => J
  | n+1 => mpv (rowJ J q2 n) q2
def rowR (J q2 : ℕ) : ℕ → ℕ
  | 0 => 2^104
  | n+1 => mpv (rowR J q2 n) (rowJ J q2 n)
theorem table_eq (q2 J : ℕ) : ∀ (n i : ℕ) (acc : List ℕ), Pan.table q2 n (rowR J q2 i) (rowJ J q2 i) acc =
    ((List.range (n+1)).map fun k => rowR J q2 (i+k)).reverse++acc := by
  intro n; induction n with
  | zero => intro i acc; rfl
  | succ n ih =>
    intro i acc
    have e : Pan.table q2 (n+1) (rowR J q2 i) (rowJ J q2 i) acc = Pan.table q2 n (rowR J q2 (i+1)) (rowJ J q2 (i+1)) (rowR J q2 i::acc) := by
      show Pan.mp _ _ _ = _
      rw [Pan.mp,Pan.fc_eq,Pan.mp,Pan.fc_eq]; rfl
    rw [e,ih,List.range_succ_eq_map (n:=n+1),List.map_cons,List.map_map,List.reverse_cons,List.append_assoc]
    refine congrArg₂ _ (congrArg _ (List.map_congr_left fun k _ => ?_)) rfl
    show rowR J q2 (i+1+k) = rowR J q2 (i+(k+1))
    congr 1; omega
theorem table_tab (q2 J n : ℕ) : Pan.revL (Pan.table q2 n (2^104) J []) [] = Pan.tab (n+1) (rowR J q2) := by
  have h : Pan.table q2 n (2^104) J [] = ((List.range (n+1)).map fun k => rowR J q2 (0+k)).reverse++[] := table_eq q2 J n 0 []
  rw [h,revL_eq,List.append_nil,List.append_nil,List.reverse_reverse]
  simp only [zero_add]; rfl
/-- the rows of the table -/
def rowsV (g : Gd) : List ℕ := Pan.tab (Pan.LT+1) (rowR g.J g.q2)
theorem two104 : (nat_lit 20282409603651670423947251286016) = 2^104 := by norm_num
theorem rowsG_eq {β : Type} (z : β) (g : Gd) (k : List ℕ → β) : Pan.rowsG z g k = k (rowsV g) := by
  cases g with
  | mk nds QN J q2 a b c d =>
    have h : Pan.rowsG z ⟨nds,QN,J,q2,a,b,c,d⟩ k = Pan.fL z (Pan.revL (Pan.table q2 Pan.LT (nat_lit 20282409603651670423947251286016) J []) []) k := rfl
    rw [h,fL_eq,two104,table_tab,rowsV]
attribute [local irreducible] Pan.table rowR rowJ
/-! ### The columns -/
theorem gd_true' {b x : Bool} (h : Pan.gd b false x = true) : b = true ∧ x = true := by
  cases b
  · exact absurd h Bool.false_ne_true
  · exact ⟨rfl,h⟩
theorem eqL_eq' : ∀ {l l' : List ℕ}, Pan.eqL l l' = true → l = l'
  | [], [], _ => rfl
  | [], _::_, h => absurd h Bool.false_ne_true
  | _::_, [], h => absurd h Bool.false_ne_true
  | a::l, b::l', h => by
    have h' : Pan.gd (Nat.beq a b) false (Pan.eqL l l') = true := h
    obtain ⟨h₁,h₂⟩ := gd_true' h'
    rw [Nat.eq_of_beq_eq_true h₁,eqL_eq' h₂]
theorem colF_eq (s : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), Pan.colF s (Pan.tab n f) = pf 256 n (fun l => f l/2^s%2^256) := by
  intro n; induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f; rw [Pan.tab_succ]
    show Pan.dg (f 0) s+(Pan.colF s (Pan.tab n fun k => f (k+1)))<<<256 = _
    rw [ih,pf,Nat.shiftLeft_eq,mul_comm (2^256)]
    congr 1
    show f 0>>>s&&&(2^256-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
theorem colsF_eq (rows : List ℕ) : ∀ (n s : ℕ), Pan.colsF rows n s = Pan.tab n fun k => Pan.colF (s+256*k) rows := by
  intro n; induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s; rw [Pan.tab_succ]
    show Pan.colF s rows::Pan.colsF rows n (s+256) = _
    rw [ih]
    refine congrArg₂ _ rfl (Pan.tab_congr fun k _ => ?_)
    show Pan.colF (s+256+256*k) rows = Pan.colF (s+256*(k+1)) rows
    congr 1; ring
theorem tab_getD {n : ℕ} (F : ℕ → ℕ) {k : ℕ} (hk : k < n) (z : ℕ) : (Pan.tab n F).getD k z = F k := by
  unfold Pan.tab; simp [List.getD,hk]
theorem tab_length {α : Type} (n : ℕ) (F : ℕ → α) : (Pan.tab n F).length = n := by unfold Pan.tab; simp
theorem tab_reverse (n : ℕ) (F : ℕ → ℕ) : (Pan.tab n F).reverse = Pan.tab n fun k => F (n-1-k) := by
  unfold Pan.tab
  exact List.ext_getElem (by simp) fun k h₁ h₂ => by simp
theorem cols_table {g : Gd} {Hs Hr : List ℕ} (h : Pan.tabT g Hs Hr = true) : ColsOk (rowsV g) Hs Hr := by
  have e : Pan.tabT g Hs Hr = Pan.rowsG false g fun rows => Pan.gd (Pan.eqL (Pan.colsF rows 20 0) Hs) false
    (Pan.eqL (Pan.colsF (Pan.revL rows []) 20 0) Hr) := rfl
  rw [e,rowsG_eq] at h
  obtain ⟨h₁,h₂⟩ := gd_true' h
  have h₁ := eqL_eq' h₁
  have h₂ := eqL_eq' h₂
  have er : rowsV g = Pan.tab 1601 (rowR g.J g.q2) := by rw [rowsV,show Pan.LT+1 = 1601 from rfl]
  rw [revL_eq,List.append_nil,er,tab_reverse,colsF_eq] at h₂
  rw [er,colsF_eq] at h₁
  subst h₁ h₂
  refine ⟨tab_length _ _,tab_length _ _,fun n hn => ?_⟩
  rw [tab_getD _ hn,tab_getD _ hn,colF_eq,colF_eq,Pan.pf_sum,Pan.pf_sum]
  constructor
  · refine sum_congr rfl fun l hl => ?_
    rw [tdig,er,tab_getD _ (Finset.mem_range.mp hl),zero_add]
  · refine sum_congr rfl fun l hl => ?_
    rw [tdig,er,tab_getD _ (by omega),zero_add]
end PanPlan
end
