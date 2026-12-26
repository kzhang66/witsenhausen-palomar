/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.SplitRows

@[expose] public section

/-! E.18 split, part 3: the digits and Theorem 6.1 from separate premises.
(a) `ArcPrice`: the cost along the arc. (b) `LateRows`: residual rows for phases from `cut = 3.177` to 3.348, and `WideNear`.
(c) `EarlyLoose`: rows with tolerance 1e-8 below `cut`. The full `ArcData` does not occur. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Split
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
open Moving.Matrix.Translate (Table node12 mid12)
open MovingPanels (own)
open Inward.Jumps Inward.Jumps.Claims
open InnerPaper.Near InnerPaper.Near.TrialGrid
open Need (WideNear LateArc EarlyWindow)

set_option maxHeartbeats 17000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ δ : ℝ} {x : Fin 13 → ℝ}

/-! ### The premises -/

/-- (a) The cost along the arc: a one-sided bound of the first derivative below `cut`; second-derivative tests on `[cut, 3.348]`; the
price and the slope at the phase itself. -/
structure ArcPrice : Prop where
  slope : ∀ t ∈ Icc (0:ℝ) cut, deriv arcCost t ≤ 3e-8-2.24e-7*Real.sin (PhasePrices.ω*t)
  first : ∀ t ∈ Icc cut phase, PhasePrices.Test arcCost t 1.7e-8
  next : ∀ t ∈ Icc phase 3.348, PhasePrices.Test arcCost t 2.8e-8
  anchor : 1.17127e-16 < arcCost phase-benchmark
  edge : deriv arcCost phase ∈ Ioo (2.60e-16:ℝ) 2.602e-16

/-- (b) The residual rows from `c` on. Tolerances `1.2e-10`, `2e-10` instead of `1e-12`, `1e-11` and `3e-12`: the loss of `8.9e-17`
still fits under the margin `1.1e-16` of the price. -/
def LateRows (c : ℝ) : Prop := ∀ t ∈ Icc c 3.348, Rows t 1.2e-10 2e-10 5e-11

/-- (c) The coarse rows below `c`. -/
def EarlyLoose (c : ℝ) : Prop := ∀ t, 0 ≤ t → t < c → Rows t 1e-8 1e-8 1e-8

theorem ArcPrice.late (h : ArcPrice) (h0 : cut ≤ θ) (h1 : θ ≤ 3.348) : benchmark+1.1e-16+Fill.pen θ ≤ arcCost θ := by
  rcases le_total θ phase with hh | hh
  · exact late_price (j:=arcCost) (I:=benchmark) (a:=cut) (by unfold cut PhasePrices.d; norm_num) ⟨h0,hh⟩ h.first h.anchor.le h.edge.2.le
  · exact next_price (j:=arcCost) (I:=benchmark) (b:=3.348) (by unfold PhasePrices.d; norm_num) ⟨hh,h1⟩ h.next h.anchor.le
      ((by norm_num : (0:ℝ) ≤ 2.60e-16).trans h.edge.1.le)

theorem ArcPrice.early (h : ArcPrice) (h0 : 0 ≤ θ) (h1 : θ ≤ 3.1838) : benchmark+1.1e-9 ≤ arcCost θ := by
  rcases le_total θ cut with hh | hh
  · refine early_price (j:=arcCost) (I:=benchmark) (fun t ht => ⟨Outer.Arc.Endpoint.Right.arc_regular
      ⟨ht.1,ht.2.trans (by unfold cut phase; norm_num)⟩,h.slope t ht⟩) ?_ h0 hh
    exact h.late le_rfl (by unfold cut; norm_num)
  · have a := h.late hh (h1.trans (by norm_num))
    have b : 1.1e-9 ≤ Fill.pen θ := mid_floor hh h1
    linarith only [a,b]

/-! ### Below `c` -/

def loose_credit (θ : ℝ) (x : Fin 13 → ℝ) (n : Outer.Rows.Twelve.Panel) (j V : ℝ) : Prop :=
  let U := Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ)
  let A := error 1e-8 1e-8 V
  let G := max (TrialCost.score classical 44 U-A) 0
  j+(0.0001*V^2+G^2/(4/101))-5.6*A*V-1.35*1e-8*V ≤ Outer.fittedJ (classical.source.restrict (Icc (-44) 44)) 0.04 U

/-- The credit of a trial with coarse rows, for any lift window `s`, scales `l` and rows whose margin is at least the weak one. -/
theorem loose_of_rows (h : Rows θ 1e-8 1e-8 1e-8) (hj0 : classical.optimum+1.1e-9 ≤ arcCost θ)
    (hₗ : 0 ≤ θ) (hᵣ : θ ≤ 3.355) (hx : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ))
    (hv : Moving.Short (delta12 θ x)) (s : Fin 32) {l : Fin 8 → ℝ} {P : MovingPanels.Panel}
    (b : Box true (shortCuts θ) (delta12 θ x))
    (hh : Controls classical (shortCuts θ) (delta12 θ x) (shortTrial s θ (delta12 θ x)))
    (hm : Forms classical P l (delta12 θ x) (shortTrial s θ (delta12 θ x)))
    (hw : 0 ≤ MovingPanels.form (MovingPanels.upper P) (MovingPanels.magnitude l (delta12 θ x)) →
      0.0001*contribution classical (shortCuts θ) (delta12 θ x) false^2+
      0.0001*contribution classical (shortCuts θ) (delta12 θ x) true^2 ≤
      MovingPanels.form (MovingPanels.lower P) (MovingPanels.magnitude l (delta12 θ x))-
        MovingPanels.form (MovingPanels.upper P) (MovingPanels.magnitude l (delta12 θ x))/(4/101)) :
    loose_credit θ x s (classical.optimum+1.1e-9) (total classical (shortCuts θ) (delta12 θ x)) := by
  have hp : classical.σ = 5 := rfl
  have h₀ := (short_ends θ).1
  have h₁ := (short_ends θ).2
  have r := short_grid hₗ hᵣ s hv.cap
  have hL : (0:ℝ) < 44 := by norm_num
  obtain ⟨he,hg,hj',hs⟩ := h.initial (fun i => (hv.cap i).trans (by norm_num)) r
  have R := canonical_rows hp hL r h₀ h₁
  have q := partition r h₀ h₁
  have I := initial hp hL r q (by norm_num : (0:ℝ) ≤ 1e-8) hg hj'
    (fun t ht i x hx => hs t ht i x (by simpa only [q.left,q.right] using! hx))
  let C := shortTrial s θ (delta12 θ x)
  let V := total classical (shortCuts θ) (delta12 θ x)
  let A := error 1e-8 1e-8 V
  let M := MovingPanels.form (MovingPanels.upper P) (MovingPanels.magnitude l (delta12 θ x))
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hw' : (∑ i, Central.dens classical (shortCuts θ i)*(delta12 θ x i)^2) = V^2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
      mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _))).symm
  have init (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      V13.Flow.fieldNorm C (Central.dens classical) t (V13.Flow.Gfield C (Central.dens classical) 0.04 0) ≤ A := by
    rw [R.origin t ht]
    refine Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _,?_⟩
    apply extended hp b ht hV hw' (R.initial 0 (by norm_num)).integrable_sq
      (R.initial t ht).integrable_sq I.err
    filter_upwards [R.off t ht,I.strip t ht] with x hx hy
    exact ⟨hx,hy⟩
  obtain ⟨hj,hM,hscore⟩ := integrated hp r b hV hw' (by norm_num : (0:ℝ) ≤ 1e-8) I.trace hh init hm.1 hm.2
  rw [R.cost] at hj
  rw [R.terminal] at hscore
  change _ ≤ Outer.fittedJ (mu classical 44) 0.04 (signal C (edges C) 1) at hj
  change TrialCost.score classical 44 (signal C (edges C) 1) ≤ _ at hscore
  have hsig : signal C (edges C) 1 = Outer.Rows.Twelve.piecewise s x (Outer.Arc.argument θ) := short_signal hx s
  rw [hsig] at hj hscore
  have hg' := pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_iff_le_add'.mpr hscore) (Real.sqrt_nonneg M)) 2
  rw [Real.sq_sqrt hM] at hg'
  have hw := hw hM
  have hsum : contribution classical (shortCuts θ) (delta12 θ x) false^2+
      contribution classical (shortCuts θ) (delta12 θ x) true^2 = V^2 := by rw [contribution_sum,hw']
  have hg'' := div_le_div_of_nonneg_right hg' (by norm_num : (0:ℝ) ≤ 4/101)
  have hval : classical.optimum+1.1e-9 ≤ V13.Flow.fitted C (Central.dens classical) 0.04 0 := hj0.trans he.ge
  rw [show dc true = 1.35 by norm_num [dc]] at hj
  let B := MovingPanels.form (MovingPanels.lower P) (MovingPanels.magnitude l (delta12 θ x))
  let U := Outer.Rows.Twelve.piecewise s x (Outer.Arc.argument θ)
  let F := Outer.fittedJ (mu classical 44) 0.04 U
  have hj₁ : V13.Flow.fitted C (Central.dens classical) 0.04 0+B-5.6*A*V-1.35*1e-8*V ≤ F := hj
  have hw₁ : 0.0001*contribution classical (shortCuts θ) (delta12 θ x) false^2+
      0.0001*contribution classical (shortCuts θ) (delta12 θ x) true^2 ≤ B-M/(4/101) := hw
  have hg₁ : (max (TrialCost.score classical 44 U-A) 0)^2/(4/101) ≤ M/(4/101) := hg''
  show classical.optimum+1.1e-9+(0.0001*V^2+(max (TrialCost.score classical 44 U-A) 0)^2/(4/101))-
    5.6*A*V-1.35*1e-8*V ≤ F
  linarith only [hval,hj₁,hg₁,hw₁,hsum]

theorem loose_budget {A V n : ℝ} (hV : 0 ≤ V) (hA : A^2 = (1e-8)^2+2.3*(1e-8)^2*V) :
    -3e-11 ≤ 0.0001*V^2+4/10100*n^2-5.6*A*V-2*A*n-1.35*1e-8*V := by
  nlinarith [sq_nonneg (n-2525*A),sq_nonneg (0.000075*V-2.8*A),sq_nonneg (V-0.00028),hV,hA]

/-- A comparison signal costs at least `1.07e-9` more than the optimum. -/
theorem loose_gap (hθ : 0 ≤ θ) (hmax : θ ≤ 3.356) {n : Outer.Rows.Twelve.Panel} {V : ℝ} (hV : 0 ≤ V)
    (hc : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ))
    (hi : loose_credit θ x n (classical.optimum+1.1e-9) V) (he : compare12 θ x δ) : 1.07e-9 ≤ δ := by
  obtain ⟨S,hs,hv⟩ := he
  obtain ⟨_,hd⟩ := Outer.Rows.Twelve.eligible_data hθ hmax hc hs n
  let U := Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ)
  let A := error 1e-8 1e-8 V
  let g := max (TrialCost.score classical 44 U-A) 0
  let N := Outer.Debit.norm classical 44 U S
  have hcur := Outer.Debit.twelve (hs.arc rfl hθ hmax hc n)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hdir := TrialCost.score_direction (by norm_num : (0:ℝ) ≤ 44) hd
  have hs' : -2*(A+g)*N ≤ deriv (path classical 44 U S) 0 := by
    have hg : TrialCost.score classical 44 U-A ≤ g := le_max_left _ _
    refine le_trans ?_ hdir
    show -2*(A+g)*N ≤ -2*N*TrialCost.score classical 44 U
    linarith only [mul_le_mul_of_nonneg_right hg hN]
  have hl : classical.optimum+1.1e-9+(0.0001*V^2+g^2/(4/101))-5.6*A*V-1.35*1e-8*V ≤ path classical 44 U S 0 := by
    rw [path,show Outer.along U S 0 = U by funext x; simp [Outer.along]]
    exact hi
  have h₁ := Variation.moving_gram (di:=0.0001) (do':=0) (v₁:=V) (v₂:=0) (dw:=4/10100) hcur (by norm_num) (le_refl (g^2))
    (by rw [show (0.04:ℝ)-4/10100 = 4/101 by norm_num]; linarith only []) hl hs'
  have h₂ : path classical 44 U S 1 = Outer.fittedJ (classical.source.restrict (Icc (-44) 44)) 0.04 S := by
    rw [path,show Outer.along U S 1 = S by ext; simp [Outer.along]]
  replace h₁ := h₁.trans_eq h₂
  have hb := loose_budget (A:=A) (V:=V) (n:=N) hV (Real.sq_sqrt (by positivity))
  have h₃ : classical.optimum+1.1e-9+0.0001*V^2+0*(0:ℝ)^2+4/10100*N^2-5.6*A*V-2*A*N-1.35*1e-8*V ≤
      classical.optimum+δ := h₁.trans hv
  linarith only [h₃,hb]

/-- The conclusion below `c`. -/
def EarlyOut (c : ℝ) : Prop := ∀ (θ : ℝ) (x : Fin 13 → ℝ), 0 ≤ θ → θ < c → Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ) →
  Moving.Short (delta12 θ x) → ∀ δ, compare12 θ x δ → 1.07e-9 ≤ δ

/-- What E.19 has to give at one phase below `c`: lifts of some window `s`, its forms and the weak margin. -/
def LooseAt (θ : ℝ) : Prop := ∀ x : Fin 13 → ℝ, Moving.Short (delta12 θ x) → ∃ (s : Fin 32) (l : Fin 8 → ℝ) (P : MovingPanels.Panel),
    Controls classical (shortCuts θ) (delta12 θ x) (shortTrial s θ (delta12 θ x)) ∧
    Forms classical P l (delta12 θ x) (shortTrial s θ (delta12 θ x)) ∧
    (0 ≤ MovingPanels.form (MovingPanels.upper P) (MovingPanels.magnitude l (delta12 θ x)) →
      0.0001*contribution classical (shortCuts θ) (delta12 θ x) false^2+
      0.0001*contribution classical (shortCuts θ) (delta12 θ x) true^2 ≤
      MovingPanels.form (MovingPanels.lower P) (MovingPanels.magnitude l (delta12 θ x))-
        MovingPanels.form (MovingPanels.upper P) (MovingPanels.magnitude l (delta12 θ x))/(4/101))

theorem LooseAt.of_early {k : Fin 32} {rows : List (List Int)} (w : EarlyWindow k rows)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) : LooseAt θ := by
  intro x hv
  have hu := arc_scales (p:=classical) rfl k hl hr
  refine ⟨k,arcLambda k,own (MovingPanels.twelve k) rows,short_controls rfl hv k hl hr,
    Moving.Matrix.forms12 rfl hv k hl hr rows (Moving.Matrix.Translate.covers12 rfl hv k hl hr rows (w.table θ hl hr _ hv)),fun _ => ?_⟩
  have hw := (Need.early_panel k rows w.margin).weight (c:=shortCuts θ)
    (fun i => (hu i).2.1.le) (fun i => (hu i).2.2.1.le) (delta12 θ x)
  rw [show (0.04:ℝ)-4/10100 = 4/101 by norm_num] at hw
  linarith only [hw,sq_nonneg (contribution classical (shortCuts θ) (delta12 θ x) false),
    sq_nonneg (contribution classical (shortCuts θ) (delta12 θ x) true)]

/-- A window with the original strong margin serves as well. -/
theorem LooseAt.of_arc {k : Fin 32} {rows : List (List Int)} (w : ArcWindow k rows)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) : LooseAt θ := by
  intro x hv
  have hu := arc_scales (p:=classical) rfl k hl hr
  refine ⟨k,arcLambda k,own (MovingPanels.twelve k) rows,short_controls rfl hv k hl hr,
    Moving.Matrix.forms12 rfl hv k hl hr rows (Moving.Matrix.Translate.covers12 rfl hv k hl hr rows (w.table θ hl hr _ hv)),fun hM => ?_⟩
  have hw := (Entry.own8 w.margin).weight (c:=shortCuts θ)
    (fun i => (hu i).2.1.le) (fun i => (hu i).2.2.1.le) (delta12 θ x)
  norm_num only at hw ⊢
  linarith only [hw,hM,sq_nonneg (contribution classical (shortCuts θ) (delta12 θ x) false),
    sq_nonneg (contribution classical (shortCuts θ) (delta12 θ x) true)]

theorem early_out {c : ℝ} (hc : c ≤ 3.1838) (hP : ArcPrice) (hR : EarlyLoose c)
    (hw : ∀ θ, 0 ≤ θ → θ < c → LooseAt θ) : EarlyOut c := by
  intro θ x h0 h1 hx hv δ he
  have h2 : θ ≤ 3.1838 := h1.le.trans hc
  obtain ⟨k,hl,hr',_⟩ := cover_twelve (p:=classical) rfl h0 (h2.trans (by norm_num [phase]))
  have hb : θ ≤ 3.355 := h2.trans (by norm_num)
  obtain ⟨s,l,P,hh,hm,hw'⟩ := hw θ h0 h1 x hv
  have hj : classical.optimum+1.1e-9 ≤ arcCost θ := by linarith only [hP.early h0 h2,eq_6_4_left]
  exact loose_gap h0 (hb.trans (by norm_num)) (Real.sqrt_nonneg _) hx
    (loose_of_rows (hR θ h0 h1) hj h0 hb hx hv s ⟨by decide,fun i => (arc_scales (p:=classical) rfl k hl hr' i).1,hv.cap⟩ hh hm hw') he

/-! ### From `c` on -/

def late_credit (θ : ℝ) (x : Fin 13 → ℝ) (n : Outer.Rows.Twelve.Panel) :=
  TrialCost.credit classical 44 (Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ))
    (TrialGrid.price12 θ) (Fill.Align.portion classical θ x false)
    (Fill.Align.portion classical θ x true) 1.35 2e-10 1.2e-10

/-- What E.19 has to give from `c` on. -/
def LateOut (c : ℝ) : Prop := ∀ (θ : ℝ) (x : Fin 13 → ℝ), c ≤ θ → θ ≤ 3.348 → Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ) →
  Moving.Short (delta12 θ x) → ∃ n, late_credit θ x n

theorem late_of_window {k : Fin 32} {rows : List (List Int)} (w : ArcWindow k rows) {c : ℝ} (hc : cut ≤ c) (hP : ArcPrice)
    (hR : LateRows c) (h0 : c ≤ θ) (h1 : θ ≤ 3.348) (hx : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ))
    (hv : Moving.Short (delta12 θ x)) (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) : late_credit θ x k := by
  have hp : classical.σ = 5 := rfl
  have hu := arc_scales hp k hl hr
  have hb : Box true (shortCuts θ) (delta12 θ x) := ⟨by decide,fun i => (hu i).1,hv.cap⟩
  obtain ⟨hₗ,hᵣ⟩ := short_range k hl hr
  have ht := short_ends θ
  obtain ⟨he,hg,hj,hs⟩ := (hR θ ⟨h0,h1⟩).initial (fun i => (hv.cap i).trans (by norm_num)) (short_grid hₗ hᵣ k hv.cap)
  have ha : PathTests classical (own (MovingPanels.twelve k) rows) shortSel (shortCuts θ) (delta12 θ x)
      (arcLambda k) (shortTrial k θ (delta12 θ x)) (TrialGrid.price12 θ) 1.2e-10 2e-10 := by
    refine ⟨?_,hg,hj,hs,Moving.Matrix.forms12 rfl hv k hl hr rows
      (Moving.Matrix.Translate.covers12 rfl hv k hl hr rows (w.table θ hl hr _ hv))⟩
    refine le_trans ?_ ((hP.late (hc.trans h0) h1).trans he.ge)
    unfold TrialGrid.price12
    linarith only [eq_6_4_left]
  have H := ha.credit (L:=44) hp (by norm_num) (by norm_num) (Entry.own8 w.margin) hb
    (fun i => (hu i).2.1.le) (fun i => (hu i).2.2.1.le)
    (short_grid hₗ hᵣ k hv.cap) ht.1 ht.2 (short_controls hp hv k hl hr)
  rw [short_signal hx k,short_contribution,short_contribution] at H
  exact H

/-- The two old windows 30 and 31. -/
theorem late_of_old {c : ℝ} (hc : cut ≤ c) (hP : ArcPrice) (hR : LateRows c) (hL : LateArc) : LateOut c := by
  intro θ x h0 h1 hx hv
  have h2 : (3.177:ℝ) ≤ θ := hc.trans h0
  obtain ⟨k,hl,hr',_⟩ := cover_twelve (p:=classical) rfl (by linarith only [h2]) (h1.trans (by norm_num [phase]))
  have hk : 30 ≤ k.val := by
    by_contra! hn
    have h30 : (k.val:ℝ)+1 ≤ 30 := by exact_mod_cast hn
    linarith only [h30,hr',h2]
  obtain ⟨rows,w⟩ := hL k hk
  exact ⟨k,late_of_window w hc hP hR h0 h1 hx hv hl hr'⟩

/-- `debit_phase` with the relaxed tolerances: the loss `8.92e-17` stays below the margin `1.1e-16` of `price12`. -/
theorem late_debit {n : Outer.Rows.Twelve.Panel} (hθ : 0 ≤ θ) (hmax : θ ≤ 3.356)
    (hc : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ)) (hi : late_credit θ x n) (he : compare12 θ x δ) :
    ∃ w, Fill.pen θ + Switches.energy (Fill.Align.portion classical θ x false)
      (Fill.Align.portion classical θ x true) w < δ := by
  obtain ⟨S,hs,hv⟩ := he
  obtain ⟨_,hd⟩ := Outer.Rows.Twelve.eligible_data hθ hmax hc hs n
  unfold late_credit at hi
  have hz := TrialCost.costs (by norm_num : (0:ℝ) ≤ 44) hd hi hv
  have hb := hz.bound (I:=classical.optimum) (ε:=9e-17) (by norm_num)
    (Outer.Debit.twelve (hs.arc rfl hθ hmax hc n)) (by norm_num)
  refine ⟨Outer.Debit.norm classical 44 (Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ)) S,?_⟩
  change classical.optimum-classical.optimum+Switches.energy (Fill.Align.portion classical θ x false)
    (Fill.Align.portion classical θ x true)
    (Outer.Debit.norm classical 44 (Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ)) S) ≤
    classical.optimum-TrialGrid.price12 θ+9e-17+δ at hb
  unfold TrialGrid.price12 at hb
  linarith only [hb]

theorem changed_split {c : ℝ} (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Travel.Continuation) (hr : actualReads) (hE : EarlyOut c) (hL : LateOut c) :
    |θ-phase| < 0.021 ∧ Fill.Align.Changed (template θ (grid ht θ)) θ := by
  have hnear := InnerPaper.Near.TrialGrid.Read.nearest_phase ht ho hr
  have hs := Travel.Read.short ht ho hr
  have hm := initialMoved ht hs
  obtain ⟨u,l,hS,hS'⟩ := Travel.Read.shores ht ho g hr
  have h := Travel.Read.first_fill ht ho g hr hS hS'
  have hk : classical.k^2 = 0.04 := by norm_num [classical]
  have hfirst : compare12 θ (initialCuts θ (grid ht θ)) 1.064e-9 :=
    ⟨_,h.eligible,Fill.first_extension h.right h.left h.boundsR h.boundsL (canonical_policy ht) hk rfl⟩
  rcases lt_or_ge θ c with h' | h'
  · have := hE θ _ ho.2.1 h' hm hs _ hfirst
    norm_num at this
  obtain ⟨_,hi⟩ := hL θ _ h' hnear hm hs
  have hmax : θ ≤ 3.356 := hnear.trans (by norm_num)
  obtain ⟨_,hw⟩ := late_debit ho.2.1 hmax hm hi hfirst
  have hh := Fill.initial_phase ho.2.1 hmax hw
  have he := Travel.Read.from_debit ht ho g hr hS h hw
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,h₆⟩ := he.next hh
  have hsecond : compare12 θ (initialCuts θ (grid ht θ)) 2.125e-11 :=
    ⟨_,h₆,Fill.second_extension h₁ h₂ (canonical_policy ht) h₃ h₄ h₅ rfl⟩
  obtain ⟨w,hw'⟩ := late_debit ho.2.1 hmax hm hi hsecond
  obtain ⟨_,hθ,hh'⟩ := Fill.next_phase hh.le hw'
  have hd := Fill.Align.centered12 (initialShared θ (grid ht θ)) (grid_anchor ht θ) classical w
  exact ⟨hθ,InnerPaper.Near.TrialGrid.Read.aligned ht ho hr hθ.le hmax hd hh'⟩

/-! ### The comparisons, the digits, Theorem 6.1 -/

theorem actual_split {c : ℝ} (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hE : EarlyOut c) (hL : LateOut c) (h13 : Merge.NearCredit) :
    InnerPaper.Near.Read.ActualRows T θ (grid ht θ) := by
  obtain ⟨hθ,hm⟩ := changed_split ht ho (fun V hv => ⟨(h V hv).1,hcore V hv,he V hv⟩) hr hE hL
  have w := InnerPaper.Near.TrialGrid.Read.terminal_of_rows h he hr
  have hs := stable_at_grid h hcore he ht ho
  have hd : Fill.WideLift.sharedInterior (template θ (grid ht θ)) (grid ht θ) :=
    fun j hj hj' => template_shared _ _ j (by omega) (by omega)
  have ha := InnerPaper.Near.TrialGrid.Read.actual_setup ht ho h he hr w hθ.le hm (template_shared _ _) hs
  obtain ⟨d,hu⟩ := InnerPaper.Near.TrialGrid.Read.exits_of_kept ht ho h he hr (hθ.le.trans (by norm_num)) hd
    (hm.moved hθ.le) (h13 _ _ hθ.le hm) ha
  exact InnerPaper.Near.Read.actual_of_wide ht ho (InnerPaper.Near.Read.physical_wide_rows hr ht ho d
    (fun k => ⟨InnerPaper.Near.TrialGrid.Read.lower_of_setup hr w ht ho d k,(hu k).le⟩))

theorem comparisons_split {c : ℝ} (hr : actualReads) (hE : EarlyOut c) (hL : LateOut c)
    (h13 : Merge.NearCredit) (hn : Common.Shell.Tight.PureSamples)
    (hz : ∃ rows, Common.Shell.MotionWindow rows) : AllComparisons := by
  have hcore := Wits.Gaussian.V14.Staircase.Central77.canonical_main
  have hturn := turns
  have hy := Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93.later132
  intro T ht θ ho
  have d := InnerPaper.Near.Read.numerics_of_actual_rows hturn hcore hy
    (fun T ht θ ho => InnerPaper.Near.Read.actual_from_five ht ho (five_displacements_reads
      (actual_split hturn hcore hy hr ht ho hE hL h13))) T ht θ ho
  have hm := Numerics.moved ht d
  have hσ : classical.σ = 5 := by norm_num [classical]
  have hθ : |θ-Outer.Debit.phase| ≤ 0.00026 := d.close
  have h0 := Common.Shell.Tight.nominal10 hn.rational.physical hθ
  have hc := (changed_split ht ho (fun V hv => ⟨(hturn V hv).1,hcore V hv,hy V hv⟩) hr hE hL).2
  obtain ⟨rows,hw⟩ := hz
  exact comparisons_of_scalar ht d
    (Common.Shell.scalar_motion hσ hθ hm (Common.Shell.at_phase hθ hm h0) (fun _ =>
      Common.Shell.motion_test_suffices hσ hθ (hw.motion hθ hm (local_long hθ hm hc))))

theorem loose_of_reduced (hE : ∀ k : Fin 32, k.val < 30 → ∃ rows, EarlyWindow k rows) (hL : LateArc) (h0 : 0 ≤ θ) (h1 : θ ≤ 3.1838) :
    LooseAt θ := by
  obtain ⟨k,hl,hr,_⟩ := cover_twelve (p:=classical) rfl h0 (h1.trans (by norm_num [phase]))
  rcases lt_or_ge k.val 30 with h | h
  · obtain ⟨rows,w⟩ := hE k h
    exact .of_early w hl hr
  · obtain ⟨rows,w⟩ := hL k h
    exact .of_arc w hl hr

/-! ### The form that was asked for: tests as in `ArcData` on the whole range, sharp rows only from `3.355*30/32` on -/

/-- `ArcData` without the field `rows`. -/
structure ArcTests : Prop where
  first : ∀ t ∈ Icc (0:ℝ) phase, PhasePrices.Test arcCost t 1.7e-8
  next : ∀ t ∈ Icc phase (phase+0.070), PhasePrices.Test arcCost t 2.8e-8
  anchor : 1.17127e-16 < arcCost phase-benchmark
  edge : deriv arcCost phase ∈ Ioo (2.60e-16:ℝ) 2.602e-16

theorem ArcTests.price (h : ArcTests) : ArcPrice where
  slope t ht := (slope_of_test (j:=arcCost) h.first Outer.Arc.Endpoint.origin_price h.edge.2.le
    ⟨ht.1,ht.2.trans (by unfold cut PhasePrices.d; norm_num)⟩).2
  first t ht := h.first t ⟨le_trans (by unfold cut; norm_num) ht.1,ht.2⟩
  next t ht := h.next t ⟨ht.1,ht.2.trans (by norm_num [phase])⟩
  anchor := h.anchor
  edge := h.edge

/-- The rows of `ArcData` at one phase. -/
def SharpAt (t : ℝ) : Prop := StaticChecks classical 44 (short t) Outer.Arc.cells (Outer.Arc.argument t)
  shortSel (shortCuts t) (arcEta t) (arcZeta t)
/-- The same with `1e-8` twice. -/
def CoarseAt (t : ℝ) : Prop := StaticChecks classical 44 (short t) Outer.Arc.cells (Outer.Arc.argument t)
  shortSel (shortCuts t) 1e-8 1e-8

theorem SharpAt.rows (h : SharpAt θ) : Rows θ 1.2e-10 2e-10 5e-11 :=
  Rows.of_static h (by unfold arcEta; split <;> norm_num) (by unfold arcZeta; split <;> norm_num)
    (by unfold arcZeta; split <;> norm_num) le_rfl

theorem ArcData.tests (h : ArcData) : ArcTests := ⟨h.first,h.next,h.anchor,h.edge⟩

/-- The requested rows give the rows used here, with the boundary moved to `cut`. -/
theorem rows_move (hS : ∀ t ∈ Icc (3.355*30/32:ℝ) (phase+0.070), SharpAt t) (hR : ∀ t, 0 ≤ t → t < 3.355*30/32 → CoarseAt t) :
    LateRows cut ∧ EarlyLoose cut := by
  refine ⟨fun t ht => (hS t ⟨le_trans (by unfold cut; norm_num) ht.1,ht.2.trans (by norm_num [phase])⟩).rows,fun t h0 h1 => ?_⟩
  rcases lt_or_ge t (3.355*30/32) with h | h
  · exact Rows.of_static (hR t h0 h) le_rfl (by norm_num) le_rfl (by norm_num)
  · exact (hS t ⟨h,h1.le.trans (by norm_num [phase,cut])⟩).rows.mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Wits.Gaussian.V14.Split
end

