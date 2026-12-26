/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E19AccV_T
public import WitsBenchmark.FinGlue_T

@[expose] public section

/-! The enclosures of the segments at one point of the cube, and the entries accumulated over all segments. -/
namespace W19.Cube
open Finset
set_option autoImplicit false



/-! ### The accumulated entries that the final tests read -/
/-- `sacc i c`: cell, column; `pacc f s j`: cut, side, column; `gacc f s`: cut, side. -/
structure AccOK (P : Panel) (segs : List Seg) (Ts : List Total) (sacc : ℕ → ℕ → List Q × ℕ × ℕ)
    (pacc : ℕ → Bool → ℕ → Q × ℕ) (gacc : ℕ → Bool → Q × ℕ) : Prop where
  site : ∀ i < P.cells.length, ∀ c < P.U, siteAcc P.MT i c segs Ts = sacc i c
  price : ∀ i < P.U, ∀ s, ∀ j < P.U, priceAcc (cutAt P i) s j segs Ts = pacc (cutAt P i) s j
  grad : ∀ i < P.U, ∀ s, gradAcc (cutAt P i) s segs Ts = gacc (cutAt P i) s

end W19.Cube
