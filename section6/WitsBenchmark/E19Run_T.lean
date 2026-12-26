/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E19SiteFam_T
public import WitsBenchmark.W19BaseInst
public import WitsBenchmark.E19Speed
public import WitsBenchmark.E19Motion

@[expose] public section

/-! **The 37 windows of E.19 and E.22 as kernel tests.** `Win` is the stored data of one window (no `θ`, `v`, `t`, `a`),
`WindowRun` the list of its tests, and the three theorems `WindowRun.arc`, `.wide`, `.motion` give the consumers' windows
`ArcWindow k`, `WideWindow k`, `MotionWindow` for the rows stored in the certificate. -/
namespace W19.Cube
set_option autoImplicit false
set_option Elab.async false
open Wits.Gaussian.V14.MovingPanels (own checked twelve thirteen panel_local_0)
open Wits.Gaussian.V14.Outer.Debit.Moving (shortSel longSel)
open Wits.Gaussian.V14.Outer.Debit.Moving.Zone (arcInt wideInt)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate (node12 mid12 nodeWide midWide nodeLocal)
open Wits.Gaussian.Reference (classical)
local notation "PanelM" => Wits.Gaussian.V14.MovingPanels.Panel
local notation "getM" => Wits.Gaussian.V14.MovingPanels.get

/-- Stored data of one window. `segs` are the row blocks, `sacc`, `pacc`, `gacc` the entries accumulated over their
totals, `Z i` the 48 records of cell `i`, `RL` the cut matrix, `rows` the rows of the own panel. -/
structure Win where
  T : Table
  P : Panel
  segs : List Seg
  sacc : ℕ → ℕ → List Q × ℕ × ℕ
  pacc : ℕ → Bool → ℕ → Q × ℕ
  gacc : ℕ → Bool → Q × ℕ
  LI : ℕ → ℕ → ℤ
  lam : ℕ → ℕ
  Z : ℕ → List Rec.Site
  wlo : ℕ → ℕ
  whi : ℕ → ℕ
  RL : ℕ → ℕ → ℤ
  rows : List (List Int)

/-- Heights, cut slots, scales and lifts of the stored data are those of the project panel `P₀`. -/
def Win.headOK {m n : ℕ} (W : Win) (P₀ : PanelM) (sel : Fin n → Fin m) (scale : Fin n → ℤ) (H : ℕ) : Bool :=
  decide (W.P.H = H ∧ 0 < H ∧ n ≤ W.P.U) && decide (∀ c : Fin n, cutAt W.P c = sel c) &&
    decide (∀ c : Fin n, scale c = W.lam c ∧ 0 < W.lam c) &&
    decide (∀ i : Fin (m+1), ∀ c : Fin n, getM P₀.lifts i c = W.LI i c)


variable {m n d H : ℕ} {P₀ : PanelM} {sel : Fin n → Fin m} {scale : Fin n → ℤ} {win : Table → Bool} {a b : Int}
  {W : Win} {Ts : List Total}

theorem Win.head_ok (h : W.headOK P₀ sel scale H = true) :
    (W.P.H = H ∧ 0 < H ∧ n ≤ W.P.U) ∧ (∀ c : Fin n, cutAt W.P c = sel c) ∧
      (∀ c : Fin n, scale c = W.lam c ∧ 0 < W.lam c) ∧
      (∀ i : Fin (m+1), ∀ c : Fin n, getM P₀.lifts i c = W.LI i c) := by
  simp only [Win.headOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩



open Wits.Gaussian.V14.InnerPaper.Near (TrialGrid.ArcWindow TrialGrid.WideWindow)
open Wits.Gaussian.V14.Outer.Debit.Common.Shell (MotionWindow)




end W19.Cube
