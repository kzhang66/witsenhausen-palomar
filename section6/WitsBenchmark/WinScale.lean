/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.NeedEarly_T

@[expose] public section

/-! Merged phase windows of E.19. A window made of several old arc windows keeps the lift matrix and the scales of ONE old
window `r` (the representative); only its phase interval is wider. Here: the scales and the lift control of the family
`shortTrial r` at a phase of another old window `k`, from integer tests on the pair `(r,k)`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Merge
open Outer.Debit Outer.Debit.Moving
open Central Parameters MovingPanels Trial Zone Layer
open Moving.Matrix.Translate
set_option maxHeartbeats 17500000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {θ : ℝ}

/-- Lifts of window `r`, scales of window `k`. -/
def hybrid (r k : Fin 32) : MovingPanels.Panel :=
  ⟨(twelve k).cuts,(twelve r).lifts,(twelve r).rows,[69*(MovingPanels.D/10)]⟩
def hybridChart (r k : Fin 32) : Chart 8 11 := { shortChart k with panel := hybrid r k }
def hybridBook (k : Fin 32) (base : ℤ) (extra : Fin 8 → ℤ) : Book 8 :=
  { shortBook k with base := base, extra := extra }

/-- The integer tests of a pair: the scale of `r` is not much smaller than that of `k`, and the lift matrix of `r` keeps
the lift bound at the phases of `k`. -/
structure Pair (r k : Fin 32) : Prop where
  scale : ∀ i, 0 < arcInt r i ∧ 70*(arcInt k i)^2 ≤ 100*(arcInt r i)^2
  book : ∃ base extra, rowTest (hybridChart r k) (hybridBook k base extra) ∧
    priceTest (hybridChart r k) (hybridBook k base extra)

theorem hybrid_limit (r k : Fin 32) : raw (hybrid r k) + 1e-6 < (2.64:ℝ)^2 := by
  have h : raw (hybrid r k) = 6.9 := by
    have h' : (69*(MovingPanels.D/10))*10 = 69*MovingPanels.D := by decide +kernel
    have h'' : ((69*(MovingPanels.D/10) : ℤ):ℝ)*10 = 69*(MovingPanels.D:ℝ) := by exact_mod_cast h'
    show ((69*(MovingPanels.D/10) : ℤ):ℝ)/MovingPanels.D = 6.9
    rw [div_eq_iff D_positive.ne']
    linarith only [h'']
  rw [h]
  norm_num

theorem hybrid_entry (r k : Fin 32) : Entry 8 true (hybrid r k) 0.90 0.020 0.063 0.008 :=
  ⟨rfl,by norm_num,hybrid_limit r k,(Entry.twelve r).coeffs⟩

theorem hybrid_allowance (hp : p.σ = 5) {v : Fin 8 → ℝ} (hv : Short v) {r k : Fin 32} (h : Pair r k)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) :
    Allowance p (hybrid r k) (arcLambda k) (shortTrial r θ v) := by
  obtain ⟨ha,hb⟩ := short_range k hl hr
  have ht : |Outer.Arc.argument θ| ≤ Outer.phaseA.value :=
    Outer.phase_ellipse ha (hb.trans (by norm_num))
  have hx : (Zone.start k.val:ℝ)/Zone.den ≤ Outer.Arc.argument θ := by
    unfold Zone.start Zone.den Outer.Arc.argument
    push_cast
    norm_num
    linarith only [hl]
  have hy : Outer.Arc.argument θ ≤ (Zone.start (k.val+1):ℝ)/Zone.den := by
    unfold Zone.start Zone.den Outer.Arc.argument
    push_cast
    norm_num
    linarith only [hr]
  have g := short_grid ha hb r hv.cap
  have g' := short_ends θ
  have b := partition (L:=44) g g'.1 g'.2
  obtain ⟨-,-,hc,hb'⟩ := short_checked k
  obtain ⟨base,extra,hr',hp'⟩ := h.book
  intro t ht'
  exact combined (F:=hybridChart r k) (B:=hybridBook k base extra) hp ht' hr' hp' hb' hc
    (by change 0 < Outer.phaseA.d; decide)
    (by change 1 ≤ Outer.phaseA.value; norm_num [Outer.phaseA,Outer.Axis.value]) ht
    (by change (0:ℤ) < Zone.den; decide) hx hy hv g b

/-- The lift control of the family of window `r` at the phases of window `k`. -/
theorem pair_controls (hp : p.σ = 5) {v : Fin 8 → ℝ} (hv : Short v) {r k : Fin 32} (h : Pair r k)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) :
    Controls p (shortCuts θ) v (shortTrial r θ v) := by
  obtain ⟨ha,hb⟩ := short_range k hl hr
  have g := short_ends θ
  have e := arc_scales hp k hl hr
  exact controls (L:=44) hp (by norm_num) (hybrid_entry r k) (short_grid ha hb r hv.cap) g.1 g.2
    (fun j => (e j).2.1) (fun j => (e j).2.2.2) (fun i => twelve_shift r i v)
    (hybrid_allowance hp hv h hl hr)

/-- The scales of window `r` at the phases of window `k`. -/
theorem pair_scales (hp : p.σ = 5) {r k : Fin 32} (h : Pair r k)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) (i : Fin 8) :
    |shortCuts θ i| ≤ 33 ∧ 0 < arcLambda r i ∧ 0.63*dens p (shortCuts θ i) ≤ (arcLambda r i)^2 := by
  obtain ⟨h₁,h₂,h₃,-⟩ := arc_scales hp k hl hr i
  obtain ⟨q,s⟩ := h.scale i
  have hD := D_positive
  have q' : (0:ℝ) < arcInt r i := by exact_mod_cast q
  have s' : 70*((arcInt k i:ℤ):ℝ)^2 ≤ 100*((arcInt r i:ℤ):ℝ)^2 := by exact_mod_cast s
  have hh : 0.70*(arcLambda k i)^2 ≤ (arcLambda r i)^2 := by
    unfold arcLambda
    rw [div_pow,div_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [s']) (by positivity)
  refine ⟨h₁,div_pos q' hD,?_⟩
  change 0.90*dens p (shortCuts θ i) < _ at h₃
  linarith only [h₃,hh]

/-! ### The table of a merged window gives the forms at every phase; no width is needed, since the predictor may be the exact node. -/
theorem covers12_any {v : Fin 8 → ℝ} (hp : p.σ = 5) (hv : Short v) (r : Fin 32) (ha : 0 ≤ θ) (hb : θ ≤ 3.355)
    (rows : List (List Int))
    (h : Table p (own (twelve r) rows) (arcLambda r) shortSel (shortTrial r θ v) θ node12 θ 10 125) :
    Matrix.Coverage p (own (twelve r) rows) (arcLambda r) shortSel (shortTrial r θ v) := by
  refine h.covers (short_grid ha hb r hv.cap).join (short_widths ha hb r hv) ?_
  intro a ha' b e M K g hm hk
  exact pruned12 hp ha hb r hv ha' g ⟨ha,hb⟩ (by rw [sub_self,abs_zero]; norm_num) hm hk

theorem forms12_any {v : Fin 8 → ℝ} (hp : p.σ = 5) (hv : Short v) (r : Fin 32) (ha : 0 ≤ θ) (hb : θ ≤ 3.355)
    (rows : List (List Int))
    (h : Table p (own (twelve r) rows) (arcLambda r) shortSel (shortTrial r θ v) θ node12 θ 10 125) :
    Forms p (own (twelve r) rows) (arcLambda r) v (shortTrial r θ v) := by
  have H := short_ends θ
  exact (covers12_any hp hv r ha hb rows h).complete hp (by decide) (Matrix.envelope12 ha hb r hv) (short_grid ha hb r hv.cap)
    (L:=44) H.1 H.2 (by norm_num) (Zone.arc_minimum r) (Zone.coeff12 r) (fun i => twelve_shift r i v)

theorem coversWide_any {v : Fin 11 → ℝ} (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12) (hv : Long v) (k : Fin 4)
    (rows : List (List Int))
    (h : Table p (own (thirteen k) rows) (wideLambda k) longSel (wideTrial θ v) (θ-phase) nodeWide θ 11 140) :
    Matrix.Coverage p (own (thirteen k) rows) (wideLambda k) longSel (wideTrial θ v) := by
  refine h.covers (wide_grid hθ hv.cap).join (wide_width hθ hv) ?_
  intro a ha b e M K g hm hk
  exact prunedWide hp hθ k hv ha g hθ (by rw [sub_self,abs_zero]; norm_num) hm hk

end Wits.Gaussian.V14.Merge
end
