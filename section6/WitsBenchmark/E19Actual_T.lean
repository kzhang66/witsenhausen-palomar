/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E19Own

@[expose] public section

/-! The physical rows of a canonical solution from the displacement tables of OWN panels (E.19), in place of
`TrialGrid.actual_from_source_rows` (CP66SourceData), whose premises speak about the original rows. Same conclusion. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
open Moving.Matrix.Translate (Table node12 mid12 nodeWide midWide nodeLocal covers12 coversWide coversLocal)
open MovingPanels (own)
set_option maxHeartbeats 17000000
set_option maxRecDepth 45000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ : ℝ} {x : Fin 13 → ℝ} {c : Fin 14 → ℝ}

/-- Arc window `k` of E.19 with own rows: the margin test of the rows and the displacement table for every phase of
the window and every admissible speed. -/
structure ArcWindow (k : Fin 32) (rows : List (List Int)) : Prop where
  margin : MovingPanels.checked (own (MovingPanels.twelve k) rows) 8 236 728 = true
  table : ∀ θ : ℝ, 3.355*k.val/32 ≤ θ → θ ≤ 3.355*(k.val+1)/32 → ∀ v : Fin 8 → ℝ, Moving.Short v →
    Table classical (own (MovingPanels.twelve k) rows) (arcLambda k) shortSel (shortTrial k θ v)
      θ node12 (mid12 k) 10 125

/-- Wide window `k` of E.19 with own rows. -/
structure WideWindow (k : Fin 4) (rows : List (List Int)) : Prop where
  margin : MovingPanels.checked (own (MovingPanels.thirteen k) rows) 11 408 796 = true
  table : ∀ θ : ℝ, phase-0.12+0.06*k.val ≤ θ → θ ≤ phase-0.12+0.06*(k.val+1) → ∀ v : Fin 11 → ℝ, Moving.Long v →
    Table classical (own (MovingPanels.thirteen k) rows) (wideLambda k) longSel (wideTrial θ v)
      (θ-phase) nodeWide (midWide k) 11 140

theorem ArcData.path_own (h : ArcData) (hv : Moving.Short (delta12 θ x)) (k : Fin 32)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) (rows : List (List Int))
    (hm : Forms classical (own (MovingPanels.twelve k) rows) (arcLambda k) (delta12 θ x)
       (shortTrial k θ (delta12 θ x))) :
    PathTests classical (own (MovingPanels.twelve k) rows) shortSel (shortCuts θ) (delta12 θ x)
      (arcLambda k) (shortTrial k θ (delta12 θ x)) (price12 θ) (arcEta θ) (arcZeta θ) := by
  obtain ⟨ha,hb⟩ := short_range k hl hr
  have ht : θ ∈ Icc (0:ℝ) (phase+0.070) := ⟨ha,hb.trans (by norm_num [phase])⟩
  obtain ⟨he,hg,hj,hs⟩ := (h.rows θ ht).initial (by norm_num)
    (fun i => (hv.cap i).trans (by norm_num)) (short_grid ha hb k hv.cap)
    (short_ends θ).1 (short_ends θ).2
  refine ⟨?_,hg,hj,hs,hm⟩
  refine le_trans ?_ ((h.price ht).trans he.ge)
  unfold price12
  linarith only [eq_6_4_left]

theorem WideData.path_own (h : WideData) (hi : Reference.Rule.Block.Half.InteriorArc)
    (hv : Long (Fill.WideLift.diffcut c θ))
    (ht : |θ-phase| ≤ 0.12) (k : Fin 4) (rows : List (List Int))
    (hm : Forms classical (own (MovingPanels.thirteen k) rows) (wideLambda k) (Fill.WideLift.diffcut c θ)
       (wideTrial θ (Fill.WideLift.diffcut c θ))) :
    PathTests classical (own (MovingPanels.thirteen k) rows) longSel (wideCuts θ) (Fill.WideLift.diffcut c θ)
      (wideLambda k) (wideTrial θ (Fill.WideLift.diffcut c θ))
      (classical.optimum-4.324e-23+1e-7*(θ-phase)^2) 3e-12 3e-12 := by
  obtain ⟨he,hg,hj,hs⟩ := (h.rows θ ht).initial (by norm_num) hv.cap
    (wide_grid ht hv.cap) (wide_ends θ).1 (wide_ends θ).2
  refine ⟨?_,hg,hj,hs,hm⟩
  refine le_trans ?_ ((h.price hi ht).trans he.ge)
  linarith only [eq_6_4_left]

/-- `arcTests_credit` for own rows. -/
theorem arc_credit_own (hx : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ))
    (hv : Moving.Short (delta12 θ x)) (k : Fin 32)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) (rows : List (List Int))
    (hc : MovingPanels.checked (own (MovingPanels.twelve k) rows) 8 236 728 = true)
    (ha : PathTests classical (own (MovingPanels.twelve k) rows) shortSel (shortCuts θ) (delta12 θ x)
      (arcLambda k) (shortTrial k θ (delta12 θ x)) (price12 θ) (arcEta θ) (arcZeta θ)) :
    arc_credit θ x k := by
  have hp : classical.σ = 5 := rfl
  have hu := arc_scales hp k hl hr
  have hb : Box true (shortCuts θ) (delta12 θ x) := ⟨by decide,fun i => (hu i).1,hv.cap⟩
  obtain ⟨hₗ,hᵣ⟩ := short_range k hl hr
  have ht := short_ends θ
  have H := ha.credit (L:=44) hp (by norm_num) (by unfold arcZeta;split <;> norm_num) (Entry.own8 hc) hb
    (fun i => (hu i).2.1.le) (fun i => (hu i).2.2.1.le)
    (short_grid hₗ hᵣ k hv.cap) ht.1 ht.2 (short_controls hp hv k hl hr)
  rw [short_signal hx k,short_contribution,short_contribution] at H
  exact H

/-- `wideTests_credit` for own rows. -/
theorem wide_credit_own (hc : Fill.Align.Changed c θ) (hθ : |θ-phase| ≤ 0.021)
    (k : Fin 4) (hl : phase-0.12+0.06*k.val ≤ θ) (hr : θ ≤ phase-0.12+0.06*(k.val+1)) (rows : List (List Int))
    (hk : MovingPanels.checked (own (MovingPanels.thirteen k) rows) 11 408 796 = true)
    (ha : PathTests classical (own (MovingPanels.thirteen k) rows) longSel (wideCuts θ) (Fill.WideLift.diffcut c θ)
      (wideLambda k) (wideTrial θ (Fill.WideLift.diffcut c θ))
      (classical.optimum-4.324e-23+1e-7*(θ-phase)^2) 3e-12 3e-12) : credit13 θ c := by
  have hp : classical.σ = 5 := rfl
  have hu := wide_scales hp k hl hr
  have hv := changed_speed hc hθ
  have hb : Box false (wideCuts θ) (Fill.WideLift.diffcut c θ) :=
    ⟨by decide,fun i => (hu i).1,hv.cap⟩
  have h' : |θ-phase| ≤ 0.12 := hθ.trans (by norm_num)
  have ht := wide_ends θ
  have H := ha.credit (L:=49.4) hp (by norm_num) (by norm_num) (Entry.own11 hk) hb
    (fun i => (hu i).2.1.le) (fun i => (hu i).2.2.1.le)
    (wide_grid h' hv.cap) ht.1 ht.2 (wide_controls hp h' hv)
  rw [wide_signal (θ:=θ) (hc.moved hθ),wide_contribution,wide_contribution] at H
  rw [show dc false = 1.5 by norm_num [dc]] at H
  exact H

/-- The arc consumer: one window gives the arc credit at every phase of the window. -/
theorem ArcWindow.credit {k : Fin 32} {rows : List (List Int)} (h : ArcWindow k rows) (hA : ArcData)
    (hx : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ)) (hv : Moving.Short (delta12 θ x))
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) : arc_credit θ x k :=
  arc_credit_own hx hv k hl hr rows h.margin (hA.path_own hv k hl hr rows
    (Moving.Matrix.forms12 rfl hv k hl hr rows (covers12 rfl hv k hl hr rows (h.table θ hl hr _ hv))))

/-- The wide consumer. -/
theorem WideWindow.credit {k : Fin 4} {rows : List (List Int)} (h : WideWindow k rows) (hW : WideData)
    (hi : Reference.Rule.Block.Half.InteriorArc) (hc : Fill.Align.Changed c θ) (hθ : |θ-phase| ≤ 0.021)
    (hl : phase-0.12+0.06*k.val ≤ θ) (hr : θ ≤ phase-0.12+0.06*(k.val+1)) : credit13 θ c := by
  have hv := changed_speed hc hθ
  have h' : |θ-phase| ≤ 0.12 := hθ.trans (by norm_num)
  exact wide_credit_own hc hθ k hl hr rows h.margin (hW.path_own hi hv h' k rows
    (Moving.Matrix.formsWide rfl h' hv k rows (coversWide rfl h' hv k hl hr rows (h.table θ hl hr _ hv))))


end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end
