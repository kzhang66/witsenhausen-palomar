/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E19Score_M

@[expose] public section

/-! From the tables of own panels to the consumers of the 6.1 chain. `Table.covers` is generic in the panel, the pruning
theorems `pruned12`, `prunedWide`, `prunedLocal` speak about `qentry` of the original panel, and `qentry` does not read the
rows. The credits `arc_credit`, `credit13` are the conclusions of `arcTests_credit`, `wideTests_credit`, now for own rows. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section

namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate
open Central Parameters V13.Flow Zone Trial Phase.Ellipse Phase.Ellipse.Motion V13.FixedPath MovingPanels
set_option maxRecDepth 36000
set_option maxHeartbeats 15500000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {θ : ℝ}

theorem own_qentry {m n : ℕ} (P : MovingPanels.Panel) (rows : List (List Int)) :
    (qentry (own P rows) : Fin m → Fin n → ℝ) = qentry P := rfl

/-- `Table` of the 12-cell family for own rows gives its `Coverage`. -/
theorem covers12 {v : Fin 8 → ℝ} (hp : p.σ = 5) (hv : Short v) (k : Fin 32)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) (rows : List (List Int))
    (h : Table p (own (MovingPanels.twelve k) rows) (arcLambda k) shortSel (shortTrial k θ v)
      θ node12 (mid12 k) 10 125) :
    Coverage p (own (MovingPanels.twelve k) rows) (arcLambda k) shortSel (shortTrial k θ v) := by
  obtain ⟨ha,hb⟩ := short_range k hl hr
  have hh : mid12 k ∈ Icc (0:ℝ) 3.355 :=
    short_range k (by unfold mid12;linarith) (by unfold mid12;linarith)
  have hw : |θ-mid12 k| ≤ 0.0525 := by
    rw [abs_le]
    unfold mid12
    constructor <;> linarith only [hl,hr]
  refine h.covers (short_grid ha hb k hv.cap).join (short_widths ha hb k hv) ?_
  intro a ha' b e M K g hm hk
  exact pruned12 hp ha hb k hv ha' g hh hw hm hk

/-- `Table` of the wide 13-cell family for own rows gives its `Coverage`. -/
theorem coversWide {v : Fin 11 → ℝ} (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12)
    (hv : Long v) (k : Fin 4) (hl : phase-0.12 + 0.06*k.val ≤ θ)
    (hr : θ ≤ phase-0.12 + 0.06*(k.val+1)) (rows : List (List Int))
    (h : Table p (own (MovingPanels.thirteen k) rows) (wideLambda k) longSel (wideTrial θ v)
      (θ-phase) nodeWide (midWide k) 11 140) :
    Coverage p (own (MovingPanels.thirteen k) rows) (wideLambda k) longSel (wideTrial θ v) := by
  have hh : |midWide k-phase| ≤ 0.12 := by
    have hk : (k.val:ℝ) ≤ 3 := by exact_mod_cast (show k.val ≤ 3 by omega)
    rw [abs_le]
    unfold midWide
    constructor <;> linarith only [hk,Nat.cast_nonneg (α:=ℝ) k.val]
  have hw : |θ-midWide k| ≤ 0.0525 := by
    rw [abs_le]
    unfold midWide
    constructor <;> linarith only [hl,hr]
  refine h.covers (wide_grid hθ hv.cap).join (wide_width hθ hv) ?_
  intro a ha b e M K g hm hk
  exact prunedWide hp hθ k hv ha g hh hw hm hk

/-- `Table` of the local 13-cell family for own rows gives its `Coverage`. -/
theorem coversLocal {v : Fin 11 → ℝ} (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002)
    (hv : Long v) (rows : List (List Int))
    (h : Table p (own MovingPanels.panel_local_0 rows) Common.lam longSel (localTrial θ v)
      (θ-phase) nodeLocal phase 11 140) :
    Coverage p (own MovingPanels.panel_local_0 rows) Common.lam longSel (localTrial θ v) := by
  refine h.covers (local_grid hθ hv.cap).join (local_width hθ hv) ?_
  intro a ha b e M K g hm hk
  exact prunedLocal hp hθ hv ha g (by norm_num) hm hk

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate

namespace Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
open Central Parameters V13.Flow Zone MovingPanels Trial
set_option maxRecDepth 38000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {θ : ℝ}

/-- The Gram inequalities of the 12-cell path from the own `Coverage`. -/
theorem forms12 {v : Fin 8 → ℝ} (hp : p.σ = 5) (hv : Short v) (k : Fin 32)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) (rows : List (List Int))
    (h : Coverage p (own (MovingPanels.twelve k) rows) (arcLambda k) shortSel (shortTrial k θ v)) :
    Forms p (own (MovingPanels.twelve k) rows) (arcLambda k) v (shortTrial k θ v) := by
  obtain ⟨ha,hb⟩ := short_range k hl hr
  have H := short_ends θ
  exact h.complete hp (by decide) (envelope12 ha hb k hv) (short_grid ha hb k hv.cap)
    (L:=44) H.1 H.2 (by norm_num) (arc_minimum k) (coeff12 k) (fun i => twelve_shift k i v)

theorem formsWide {v : Fin 11 → ℝ} (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12)
    (hv : Long v) (k : Fin 4) (rows : List (List Int))
    (h : Coverage p (own (MovingPanels.thirteen k) rows) (wideLambda k) longSel (wideTrial θ v)) :
    Forms p (own (MovingPanels.thirteen k) rows) (wideLambda k) v (wideTrial θ v) := by
  have H := wide_ends θ
  exact h.complete hp (by decide) (envelopeWide hθ hv) (wide_grid hθ hv.cap)
    (L:=49.4) H.1 H.2 (by norm_num) (wide_minimum k) (coeffWide k) (fun i => wide_shift k i v)

theorem formsLocal {v : Fin 11 → ℝ} (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.002)
    (hv : Long v) (rows : List (List Int))
    (h : Coverage p (own panel_local_0 rows) Common.lam longSel (localTrial θ v)) :
    Forms p (own panel_local_0 rows) Common.lam v (localTrial θ v) := by
  have H := actual_ends (Local13.argument θ)
  exact h.complete hp (by decide) (envelopeLocal hθ hv) (local_grid hθ hv.cap)
    (L:=49.4) H.1 H.2 (by norm_num) local_minimum coeffLocal (fun i => local_shift i v)

end Wits.Gaussian.V14.Outer.Debit.Moving.Matrix
