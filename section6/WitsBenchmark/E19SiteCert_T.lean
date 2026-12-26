/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E19SiteCube_T
public import WitsBenchmark.E19ProdDefs

@[expose] public section

/-! The certificate of one window as a list of kernel tests, free of `θ`, `v`, `t`, `a`, and the three side facts
of one member of the family. The offset packs at the cuts are not stored: they are `T.restQ P k`. -/
namespace W19.Cube
open Finset
set_option autoImplicit false
set_option Elab.async false
open Wits.Gaussian (Parameters)
open Wits.Gaussian.Central (dens)
open Wits.Gaussian.V13.Flow (left right Joined)
open Wits.Gaussian.V14.Outer.Debit.Moving.Matrix (Site)
open Wits.Gaussian.V14.Outer.Debit.Moving.Zone (qentry)
open W19.Bridge (PCell)
local notation "siteMass" => Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.mass
local notation "PanelM" => Wits.Gaussian.V14.MovingPanels.Panel
local notation "PTable" => Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Table

/-- **Test of the cut row `i`**, all columns; the offset pack is computed once. -/
def cutTest (T : Table) (P : Panel) (n : ℕ) (LI : ℕ → ℕ → ℤ) (lam : ℕ → ℕ) (pacc : ℕ → Bool → ℕ → Q × ℕ)
    (gacc : ℕ → Bool → Q × ℕ) (wlo whi : ℕ → ℕ) (RL : ℕ → ℕ → ℤ) (i : ℕ) : Bool :=
  (T.restQ P (cutAt P i)).force fun X => (List.range n).all fun j =>
    cutEntryOK P pacc gacc i j X (LI (cutAt P i) j) (LI (cutAt P i+1) j) (lam j) (wlo i) (whi i) (RL i j)
/-- Test of row `i` of the project panel against the records. -/
def recTest (P' : PanelM) (n : ℕ) (LI : ℕ → ℕ → ℤ) (lam : ℕ → ℕ) (RL : ℕ → ℕ → ℤ) (sites : List Rec.Site)
    (i : ℕ) : Bool :=
  (List.range n).all fun j => Rec60.pairOK P' LI (fun c => (lam c:ℤ)) RL sites i j


/-- The side facts of the cells `C` (one `θ`, one `v`), for all `t`, `a` in `[0,1]`. -/
structure Side (p : Parameters) {m n : ℕ} (C : Fin (m+1) → PCell) (sel : Fin n → Fin m) (l : Fin n → ℝ)
    (Z : ℕ → List Rec.Site) (wlo whi : ℕ → ℕ) : Prop where
  mass : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s : Site m, 0 ≤ (rowAt Z s).m ∧
    |siteMass p C t s-((rowAt Z s).m:ℝ)/2^60| ≤ ((rowAt Z s).d:ℝ)/2^60
  slope : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ k : Fin m, |deriv (C k.castSucc).u (left (C k.succ) a)| ≤ 0.06 ∧
    |deriv (C k.succ).u (left (C k.succ) a)| ≤ 0.06
  weight : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i : Fin n, (wlo i:ℝ)/2^36 ≤ dens p (left (C (sel i).succ) t)/l i ∧
    dens p (left (C (sel i).succ) t)/l i ≤ (whi i:ℝ)/2^36




end W19.Cube
