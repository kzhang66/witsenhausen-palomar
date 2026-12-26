/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.W10Site

@[expose] public section

/-! **Geometry of the sites in the fast form**, and the kernel test of all sites of a cell. -/
namespace W10
open W19 W19.Cube Finset
set_option autoImplicit false
set_option maxRecDepth 4000

/-- `Shape.poly`; the last recurrence step is left out. -/
noncomputable def polyK {α : Type} (K : Pre) (v : Q) (l : List Q) : Q → Q → Q → (Q → α) → α :=
  List.rec (motive := fun _ => Q → Q → Q → (Q → α) → α) (fun _ _ o g => g o)
    (fun c t ih A B o g => mulK K c A fun y => (FR.qadd o y).fc fun o => List.rec (motive := fun _ => α) (g o)
      (fun _ _ _ => mulK K v B fun y => (FR.qsub (FR.times (Int.ofNat 2) y) A).fc fun y => tidyK K y fun y => ih B y o g) t) l
theorem polyK_eq {α : Type} {S : Shape} (hS : S.Fits) (v : Q) (l : List Q) (A B o : Q) (g : Q → α) :
    polyK (pre S) v l A B o g = g (S.poly v l A B o) := by
  induction l generalizing A B o g with
  | nil => rfl
  | cons c t ih =>
    show mulK (pre S) c A (fun y => (FR.qadd o y).fc fun o => List.rec (motive := fun _ => α) (g o)
      (fun _ _ _ => mulK (pre S) v B fun y => (FR.qsub (FR.times (Int.ofNat 2) y) A).fc fun y => tidyK (pre S) y fun y =>
        polyK (pre S) v t B y o g) t) = _
    rw [mulK_eq hS,Q.fc_eq,FR.qadd_eq,Shape.poly,Q.force_eq,Q.force_eq]
    cases t with
    | nil => rfl
    | cons c' t =>
      show mulK (pre S) v B _ = _
      rw [mulK_eq hS,Q.fc_eq,tidyK_eq,ih,FR.qsub_eq,FR.times_eq]
      rfl
/-- `Geo.sig`. -/
noncomputable def sigK {α : Type} (K : Pre) (G : Geo) (N : Node) (m : Q) (g : Q → α) : α :=
  mulK K m G.ginv fun t => (FR.qadd (FR.times (Int.ofNat 2) t) ⟨N.u,Int.ofNat 0,Int.ofNat 0,0,0,1⟩).fc fun v =>
  polyK K v G.coef unitQ v zeroQ fun p => (FR.qadd p G.shift).fc fun q => tidyK K q g
theorem sigK_eq {α : Type} {S : Shape} (hS : S.Fits) (G : Geo) (N : Node) (m : Q) (g : Q → α) :
    sigK (pre S) G N m g = g (G.sig S N m) := by
  unfold sigK Geo.sig Geo.arg
  rw [mulK_eq hS,Q.fc_eq,polyK_eq hS,Q.fc_eq,tidyK_eq,Q.force_eq]
  simp only [FR.qadd_eq,FR.times_eq]
  rfl

variable (T : Table)
/-- `Table.axis` from the power `X` of its slot. -/
noncomputable def axQ (X : ℤ) (k : ℤ) : Q := ⟨Int.ofNat 0,FR.mul k X,Int.ofNat 0,FR.abs k,0,1⟩
def axP (S : Shape) (j : ℕ) : ℤ := (2^(S.F.k+1):ℤ)^(T.at_ j)
theorem axQ_eq (S : Shape) (j : ℕ) (k : ℤ) : axQ (axP T S j) k = T.axis S j k := by
  unfold axQ axP Table.axis Shape.axis
  rw [FR.mul_eq,FR.abs_eq]
  rfl
/-- `Table.travel` from the two reaches. -/
noncomputable def travK (r₀ r₁ : ℕ) (N : Node) : ℕ :=
  Nat.add (Nat.succ (Nat.div (Nat.add (Nat.mul (FR.toN (FR.add N.p (Int.ofNat 1))) r₀) (Nat.mul (FR.toN (FR.add N.q (Int.ofNat 1))) r₁)) 72057594037927936)) T.skew
theorem travK_eq (i : ℕ) (N : Node) : travK T (T.reach i) (T.reach (i+1)) N = T.travel i N := by
  unfold travK Table.travel
  simp only [FR.toN_eq,FR.add_eq]
  norm_num [FR.nadd,FR.nmul,FR.ndiv,FR.nsucc]
/-- `Table.site`: `X` the power of the slot of the site, `A` the share of the window axis. -/
noncomputable def geomK {α : Type} (K : Pre) (X : ℤ) (A : Q) (r₀ r₁ : ℕ) (G : Geo) (U : Q) (N : Node) (g : Q → α) : α :=
  sN (travK T r₀ r₁ N) fun t => (FR.qadd (axQ X (Int.ofNat t)) A).fc fun m => sigK K G N m fun s => (FR.qsub s U).fc fun q => tidyK K q g
theorem geomK_eq {α : Type} {S : Shape} (hS : S.Fits) (G : Geo) (i : ℕ) (U : Q) (N : Node) (g : Q → α) :
    geomK T (pre S) (axP T S (T.n+1)) (T.axis S T.n T.skew) (T.reach i) (T.reach (i+1)) G U N g = g (T.site S G i U N) := by
  unfold geomK Table.site
  rw [sN_eq,Q.fc_eq,sigK_eq hS,Q.fc_eq,tidyK_eq,Q.force_eq,travK_eq,axQ_eq,FR.qadd_eq,FR.qsub_eq]
  rfl

/-! ### All sites of a cell -/
/-- `F` holds for the pairs of the two lists; the first list must not be shorter. -/
noncomputable def pairsK {α β : Type} (F : α → β → Bool) (l : List α) : List β → Bool :=
  fun m => List.rec (motive := fun _ => List α → Bool) (fun _ => true)
    (fun z _ ih l => List.rec (motive := fun _ => Bool) false (fun N l _ => Bool.and (F N z) (ih l)) l) m l
theorem pairsK_ok {α β : Type} {F : α → β → Bool} (d : α) (e : β) : ∀ {m : List β} {l : List α}, pairsK F l m = true →
    ∀ k < m.length, F (l.getD k d) (m.getD k e) = true
  | [],_,_,k,hk => absurd hk (Nat.not_lt_zero _)
  | _::_,[],h,_,_ => absurd h Bool.noConfusion
  | z::m,N::l,h,k,hk => by
    have h' : (F N z && pairsK F l m) = true := h
    rw [Bool.and_eq_true] at h'
    cases k with
    | zero => exact h'.1
    | succ k => exact pairsK_ok d e h'.2 k (by simpa using hk)
/-- **Test of all sites of cell `i`** with `n` columns and `MT+1` coefficients. -/
noncomputable def cellN (P : Panel) (n : ℕ) (LI : ℕ → ℕ → ℤ) (lam : ℕ → ℕ) (sacc : ℕ → ℕ → List Q × ℕ × ℕ) (i : ℕ) (Z : List Rec.Site) : Bool :=
  Bool.and (Nat.beq Z.length 48) (preK P.S fun K => forceL (T.chebs P.S) fun Ts => T.geoK P.S Ts i fun G => (cellAt P i).U.fc fun U =>
    sZ (axP T P.S (T.n+1)) fun X => (T.axis P.S T.n T.skew).fc fun A => sN (T.reach i) fun r₀ => sN (T.reach (i+1)) fun r₁ =>
    sN (Nat.succ P.MT) fun N => colsK P.H (LI i) lam (sacc i) n 0 fun Cs =>
    pairsK (fun N' z => geomK T K X A r₀ r₁ G U N' fun B => siteK 332306998946228968225951765070086144000000000000000000000 K P.S N Cs B z) T.nodes Z)
/-- The records `Z` of the 48 sites of cell `i` pass the new test. -/
def SitesN (P : Panel) (n : ℕ) (LI : ℕ → ℕ → ℤ) (lam : ℕ → ℕ) (sacc : ℕ → ℕ → List Q × ℕ × ℕ) (i : ℕ) (Z : List Rec.Site) : Prop :=
  Z.length = 48 ∧ ∀ k < 48, siteN P (P.MT+1) n (LI i) lam (sacc i) (T.siteQ P i k) (Z.getD k Rec.zeroSite) = true
theorem cellN_ok {T : Table} {P : Panel} (hS : P.S.Fits) {n : ℕ} {LI : ℕ → ℕ → ℤ} {lam : ℕ → ℕ} {sacc : ℕ → ℕ → List Q × ℕ × ℕ}
    {i : ℕ} {Z : List Rec.Site} (h : cellN T P n LI lam sacc i Z = true) : SitesN T P n LI lam sacc i Z := by
  unfold cellN at h
  obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true _ _).mp h
  have hl : Z.length = 48 := Nat.eq_of_beq_eq_true h₁
  refine ⟨hl,fun k hk => ?_⟩
  rw [preK_eq,forceL_eq,Table.geoK_eq,Q.fc_eq,sZ_eq,Q.fc_eq,sN_eq,sN_eq,sN_eq,colsK_eq] at h₂
  have h₃ := pairsK_ok ⟨0,0,0,0⟩ Rec.zeroSite h₂ k (hl ▸ hk)
  rw [geomK_eq T hS,siteK_eq Dk_lit hS] at h₃
  exact h₃
end W10
