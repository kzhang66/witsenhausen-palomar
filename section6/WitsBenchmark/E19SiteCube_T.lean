/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E19SiteTest
public import WitsBenchmark.CP70Table

@[expose] public section

/-! From one stored pair `(T, P)` of a window to the project's `Translate.Table`: for all `t`, `a` in `[0,1]`.
The marks `M`, the centres `U` and the reference logarithms `τ` are chosen for each observed site. -/
namespace W19.Cube
open Finset
set_option autoImplicit false
set_option Elab.async false
open Wits.Gaussian (Parameters)
open Wits.Gaussian.Central (dens)
open Wits.Gaussian.V13.Flow (left right val Joined)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix (Site Samples ix location samples qcol Recorded)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate (sumG finiteCuts bulkFits allowance Predictor
  Selection)
open Wits.Gaussian.V14.Outer.Debit.Moving.Zone (qentry)
open Wits.Gaussian.V14.Phase.Ellipse.Motion.Logistic (Admissible)
open W19.Bridge (PCell data off meshY meshJ siteSum)
open W19.Glue (ix_fst)
open W19.Table (stepB)
local notation "siteMass" => Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.mass
local notation "PanelM" => Wits.Gaussian.V14.MovingPanels.Panel
local notation "PTable" => Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Table
variable {m n d : ℕ}

/-- `T.Covers` with one more fact at the same marks: `X k` encloses `r - left` at the cut `k`. -/
def CoversX (T : Table) (P : Panel) (C : Fin (m+1) → PCell) (a r : ℝ) (A : Fin (m+1) → Fin n → ℝ) (d : ℕ)
    (X : ℕ → Q) : Prop :=
  (∀ i, left (C i) a < right (C i) a) ∧ ∃ e : Fin (d+1) → ℝ, Admissible (stepB P d) e ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s : Site m, ∃ (M : Marks P.S.L) (U τ : ℕ → ℝ),
      PanelOK P M (data C a r A U τ) ∧
      Rows P M (meshY (stepB P d) e P.H) (meshJ (stepB P d) e P.H) ∧
      Mem P.S M 56 (off C a r U (ix s).1 (location C t s)) (T.siteQ P (ix s).1 (ix s).2) ∧
      |off C a r U (ix s).1 (location C t s)| *2^56 ≤ (cellAt P (ix s).1).bz ∧
      ∀ k : Fin m, Mem P.S M 56 (r-left (C k.succ) a) (X k)

/-! ### Records of the sites, cell by cell -/
/-- Record of site `b`; `Z i` lists the records of cell `i`. -/
def rowAt (Z : ℕ → List Rec.Site) (b : ℕ) : Rec.Site := (Z (b/48)).getD (b%48) Rec.zeroSite
/-- All records of the cells `0 .. N-1`. -/
def allRows (Z : ℕ → List Rec.Site) (N : ℕ) : List Rec.Site := (List.range N).flatMap Z

theorem allRows_ok {Z : ℕ → List Rec.Site} : ∀ {N : ℕ}, (∀ i < N, (Z i).length = 48) →
    (allRows Z N).length = N*48 ∧ ∀ b < N*48, (allRows Z N).getD b Rec.zeroSite = rowAt Z b
  | 0,_ => ⟨rfl,fun b hb => absurd hb (by omega)⟩
  | N+1,h => by
    obtain ⟨h₁,h₂⟩ := allRows_ok (N:=N) fun i hi => h i (by omega)
    have e : allRows Z (N+1) = allRows Z N++Z N := by
      unfold allRows
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    have hN := h N (by omega)
    refine ⟨by rw [e,List.length_append,h₁,hN]; ring,fun b hb => ?_⟩
    rw [e]
    by_cases hb' : b < N*48
    · rw [←h₂ b hb',List.getD_eq_getElem?_getD,List.getElem?_append_left (h₁ ▸ hb'),
        ←List.getD_eq_getElem?_getD]
    · have e₁ : b/48 = N := by omega
      have e₂ : b%48 = b-N*48 := by omega
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [h₁]; omega),h₁]
      unfold rowAt
      rw [e₁,e₂,List.getD_eq_getElem?_getD]

theorem ix_snd (s : Site m) : ((ix s).2:ℕ) = (s:ℕ)%48 := by
  unfold ix
  rw [finProdFinEquiv_symm_apply]
  exact Fin.coe_modNat s
theorem rowAt_site (Z : ℕ → List Rec.Site) (s : Site m) :
    rowAt Z s = (Z (ix s).1).getD (ix s).2 Rec.zeroSite := by
  rw [ix_fst,ix_snd]
  rfl

/-- The samples written in the records. -/
noncomputable def samplesZ (n m : ℕ) (Z : ℕ → List Rec.Site) (lift : Site m → Fin n → ℝ) :
    Samples n ((m+1)*48) where
  mass b := ((rowAt Z b).m:ℝ)/2^60
  dev b := ((rowAt Z b).d:ℝ)/2^60
  lift := lift
  mid b j := (Rec.atD (rowAt Z b).u j:ℝ)/2^36
  radius b j := (Rec.atD (rowAt Z b).ρ j:ℝ)/2^36

/-! ### One site at its own marked point -/

/-! ### The cuts at one marked point -/

/-! ### `Recorded` -/
theorem rec_at {t : ℝ} {C : Fin (m+1) → PCell} {A : Fin (m+1) → Fin n → ℝ} {l : Fin n → ℝ} (P' : PanelM)
    {LI : ℕ → ℕ → ℤ} {lam : ℕ → ℕ} (hA : ∀ i c, A i c = (LI i c:ℝ)/Dk)
    (hl : ∀ c, l c = (lam c:ℝ)/Dk) (hlam : ∀ c < n, 0 < lam c) {Z : ℕ → List Rec.Site}
    (hZ : ∀ i < m+1, (Z i).length = 48) {RL : ℕ → ℕ → ℤ}
    (hc : Rec60.recOK P' n LI (fun i => (lam i:ℤ)) RL (allRows Z (m+1)) = true) :
    Recorded P' (samplesZ n m Z (samples C t (qcol A l))) (fun i j => (RL i j:ℝ)/2^36) := by
  obtain ⟨h₁,h₂⟩ := allRows_ok hZ
  refine Rec60.rec_ok ⟨h₁,fun b => ?_,fun b => ?_,fun b j => ?_,fun b j => ?_,fun b i => ?_⟩ hc
  · rw [h₂ b b.isLt]; rfl
  · rw [h₂ b b.isLt]; rfl
  · rw [h₂ b b.isLt]; rfl
  · rw [h₂ b b.isLt]; rfl
  · show A (ix b).1 i/l i = _
    have hD : (0:ℝ) < Dk := Dk_pos
    have hp : (0:ℝ) < lam i := by exact_mod_cast hlam i i.isLt
    rw [hA,hl,ix_fst]
    push_cast
    field_simp

/-! ### The whole cube -/
/-- What the kernel tests of the certificate and the three facts on masses, slopes and weights say for one
window: `Z` records of the sites, `X` offsets at the cuts, `wlo`, `whi` row weights, `RL` cut entries. -/
structure CertOK (p : Parameters) (T : Table) (P : Panel) (P' : PanelM) (C : Fin (m+1) → PCell)
    (sel : Fin n → Fin m) (l : Fin n → ℝ) (segs : List Seg) (Ts : List Total)
    (sacc : ℕ → ℕ → List Q × ℕ × ℕ) (pacc : ℕ → Bool → ℕ → Q × ℕ) (gacc : ℕ → Bool → Q × ℕ)
    (LI : ℕ → ℕ → ℤ) (lam : ℕ → ℕ) (Z : ℕ → List Rec.Site) (X : ℕ → Q) (wlo whi : ℕ → ℕ)
    (RL : ℕ → ℕ → ℤ) : Prop where
  chain : chainOK (-(57*P.H)) segs (57*P.H+1) = true
  height : 0 < P.H
  acc : AccOK P segs Ts sacc pacc gacc
  cut : ∀ c : Fin n, cutAt P c = sel c
  cols : n ≤ P.U
  lift : ∀ (i : Fin (m+1)) (c : Fin n), Wits.Gaussian.V14.MovingPanels.get P'.lifts i c = LI i c
  scale : ∀ c, l c = (lam c:ℝ)/Dk
  pos : ∀ c < n, 0 < lam c
  sites : ∀ i < m+1, SitesOK T P n LI lam sacc i (Z i)
  rows : ∀ i < n, cutRowTest P n LI lam pacc gacc X wlo whi RL i = true
  record : Rec60.recOK P' n LI (fun i => (lam i:ℤ)) RL (allRows Z (m+1)) = true
  mass : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s : Site m, 0 ≤ (rowAt Z s).m ∧
    |siteMass p C t s-((rowAt Z s).m:ℝ)/2^60| ≤ ((rowAt Z s).d:ℝ)/2^60
  slope : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ k : Fin m, |deriv (C k.castSucc).u (left (C k.succ) a)| ≤ 0.06 ∧
    |deriv (C k.succ).u (left (C k.succ) a)| ≤ 0.06
  weight : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i : Fin n, (wlo i:ℝ)/2^36 ≤ dens p (left (C (sel i).succ) t)/l i ∧
    dens p (left (C (sel i).succ) t)/l i ≤ (whi i:ℝ)/2^36




end W19.Cube
