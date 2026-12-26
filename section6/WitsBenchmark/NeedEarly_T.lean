/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.NeedNear

@[expose] public section

/-! Shortcut 2. For phases `θ ≤ phase-0.12` the twelve-cell comparison is used once, only to exclude the phase:
`pen θ ≥ 1.296e-9` against a debit of `1.064e-9`. So no energy is needed there: the matrix test may use `τ = 4/101` and
the diagonal `5e-4` (instead of `0.032`, `0.0236`, `0.0728`), and the residuals of E.18 may be `1e-8` (instead of `1e-12`, `1e-11`). -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.MovingPanels
set_option maxHeartbeats 10000000
set_option maxRecDepth 26000
set_option autoImplicit false
variable {n : ℕ}

/-- The weaker margin test of a panel. -/
def checkedEarly (p : Panel) (n : Nat) : Bool := ratioTest p n 101 10000 5 5 (weight p) && boxTest p n

theorem early_entry (p : Panel) (i j : Fin n) : Z p 101 i j ≤ lower p i j - upper p i j/(4/101) := by
  rw [recover]
  unfold lower upper
  push_cast
  ring_nf
  linarith

theorem early_form (p : Panel) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    form (Z p 101) x ≤ form (lower p) x - form (upper p) x/(4/101) := by
  unfold form
  simp only [div_eq_mul_inv,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (early_entry p i j) (hx i)) (hx j)
  rw [div_eq_mul_inv] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem early_bound {P : Panel} (h : checkedEarly P n = true) (f l v : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hl : ∀ i, 0 ≤ l i) (hs : ∀ i, 0.90*f i ≤ (l i)^2) :
    debit 0.00045 0.00045 f v ≤ form (lower P) (magnitude l v) - form (upper P) (magnitude l v)/(4/101) := by
  simp only [checkedEarly,Bool.and_eq_true] at h
  refine le_trans ?_ ((lower_form h.1 h.2 (by decide) (by decide) (magnitude l v)).trans
    (early_form P _ (fun i => mul_nonneg (hl i) (abs_nonneg _))))
  exact apply_scales hf hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
end Wits.Gaussian.V14.MovingPanels

namespace Wits.Gaussian.V14.Need
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
open Moving.Matrix.Translate (Table node12 mid12)
open MovingPanels (own)
open Inward.Jumps Inward.Jumps.Claims
open InnerPaper.Near InnerPaper.Near.TrialGrid
set_option maxHeartbeats 17000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ δ : ℝ} {x : Fin 13 → ℝ}

theorem early_panel (k : Fin 32) (rows : List (List Int))
    (h : MovingPanels.checkedEarly (own (MovingPanels.twelve k) rows) 8 = true) :
    Entry 8 true (own (MovingPanels.twelve k) rows) 0.90 0.00045 0.00045 (4/10100) := by
  refine ⟨rfl,by norm_num,(Entry.twelve k).limit,?_⟩
  rw [show (0.04:ℝ)-4/10100 = 4/101 by norm_num]
  exact MovingPanels.early_bound h

/-- The credit without energies. -/
def early_credit (θ : ℝ) (x : Fin 13 → ℝ) (n : Outer.Rows.Twelve.Panel) (j V : ℝ) : Prop :=
  let U := Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ)
  let A := error 1e-8 5e-11 V
  let G := max (TrialCost.score classical 44 U-A) 0
  j+(0.00045*V^2+G^2/(4/101))-5.6*A*V-1.35*1e-8*V ≤ Outer.fittedJ (classical.source.restrict (Icc (-44) 44)) 0.04 U

/-- What E.18 has to give at the early phases. -/
structure EarlyRows (θ : ℝ) : Prop where
  price : classical.optimum+Fill.pen θ-1e-11 ≤ arcCost θ
  rows : StaticChecks classical 44 (Moving.Trial.short θ) Outer.Arc.cells (Outer.Arc.argument θ)
      shortSel (shortCuts θ) 1e-8 1e-8

theorem early_credit_own (h : EarlyRows θ) (hx : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ))
    (hv : Moving.Short (delta12 θ x)) (k : Fin 32)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) (rows : List (List Int))
    (hc : MovingPanels.checkedEarly (own (MovingPanels.twelve k) rows) 8 = true)
    (hm : Forms classical (own (MovingPanels.twelve k) rows) (arcLambda k) (delta12 θ x)
       (shortTrial k θ (delta12 θ x))) :
    early_credit θ x k (classical.optimum+Fill.pen θ-1e-11) (total classical (shortCuts θ) (delta12 θ x)) := by
  have hp : classical.σ = 5 := rfl
  have hu := arc_scales hp k hl hr
  have b : Box true (shortCuts θ) (delta12 θ x) := ⟨by decide,fun i => (hu i).1,hv.cap⟩
  obtain ⟨hₗ,hᵣ⟩ := short_range k hl hr
  have h₀ := (short_ends θ).1
  have h₁ := (short_ends θ).2
  have r := short_grid hₗ hᵣ k hv.cap
  have hh := short_controls hp hv k hl hr
  have hL : (0:ℝ) < 44 := by norm_num
  obtain ⟨he,hg,hj',hs⟩ := h.rows.initial hL (fun i => (hv.cap i).trans (by norm_num)) r h₀ h₁
  have R := canonical_rows hp hL r h₀ h₁
  have q := partition r h₀ h₁
  have I := initial hp hL r q (by norm_num : (0:ℝ) ≤ 5e-11) hg hj'
    (fun t ht i x hx => hs t ht i x (by simpa only [q.left,q.right] using! hx))
  let C := shortTrial k θ (delta12 θ x)
  let V := total classical (shortCuts θ) (delta12 θ x)
  let A := error 1e-8 5e-11 V
  let M := MovingPanels.form (MovingPanels.upper (own (MovingPanels.twelve k) rows)) (MovingPanels.magnitude (arcLambda k) (delta12 θ x))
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
  have hsig : signal C (edges C) 1 = Outer.Rows.Twelve.piecewise k x (Outer.Arc.argument θ) := short_signal hx k
  rw [hsig] at hj hscore
  have hg' := pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_iff_le_add'.mpr hscore) (Real.sqrt_nonneg M)) 2
  rw [Real.sq_sqrt hM] at hg'
  have hw := (early_panel k rows hc).weight
    (fun i => (hu i).2.1.le) (fun i => (hu i).2.2.1.le) (delta12 θ x)
  rw [show (0.04:ℝ)-4/10100 = 4/101 by norm_num] at hw
  have hsum : contribution classical (shortCuts θ) (delta12 θ x) false^2+
      contribution classical (shortCuts θ) (delta12 θ x) true^2 = V^2 := by rw [contribution_sum,hw']
  have hg'' := div_le_div_of_nonneg_right hg' (by norm_num : (0:ℝ) ≤ 4/101)
  have hval : classical.optimum+Fill.pen θ-1e-11 ≤ V13.Flow.fitted C (Central.dens classical) 0.04 0 := h.price.trans he.ge
  rw [show dc true = 1.35 by norm_num [dc]] at hj
  let B := MovingPanels.form (MovingPanels.lower (own (MovingPanels.twelve k) rows)) (MovingPanels.magnitude (arcLambda k) (delta12 θ x))
  let U := Outer.Rows.Twelve.piecewise k x (Outer.Arc.argument θ)
  let F := Outer.fittedJ (mu classical 44) 0.04 U
  have hj₁ : V13.Flow.fitted C (Central.dens classical) 0.04 0+B-5.6*A*V-1.35*1e-8*V ≤ F := hj
  have hw₁ : 0.00045*contribution classical (shortCuts θ) (delta12 θ x) false^2+
      0.00045*contribution classical (shortCuts θ) (delta12 θ x) true^2 ≤ B-M/(4/101) := hw
  have hg₁ : (max (TrialCost.score classical 44 U-A) 0)^2/(4/101) ≤ M/(4/101) := hg''
  show classical.optimum+Fill.pen θ-1e-11+(0.00045*V^2+(max (TrialCost.score classical 44 U-A) 0)^2/(4/101))-
    5.6*A*V-1.35*1e-8*V ≤ F
  linarith only [hval,hj₁,hg₁,hw₁,hsum]

theorem early_budget {A V n : ℝ} (hV : 0 ≤ V) (hA : A^2 = (1e-8)^2+2.3*(5e-11)^2*V) :
    -2e-11 ≤ 0.00045*V^2+4/10100*n^2-5.6*A*V-2*A*n-1.35*1e-8*V := by
  nlinarith [sq_nonneg (n-2525*A),sq_nonneg (0.0002*V-2.8*A),sq_nonneg (V-0.0000675),sq_nonneg (V-1.2e-12),hV,hA]

/-- The early phases are excluded: a comparison signal costs at least `pen θ` more than the optimum. -/
theorem early_gap (hθ : 0 ≤ θ) (hmax : θ ≤ 3.356) {n : Outer.Rows.Twelve.Panel} {V : ℝ} (hV : 0 ≤ V)
    (hc : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ))
    (hi : early_credit θ x n (classical.optimum+Fill.pen θ-1e-11) V) (he : compare12 θ x δ) :
    Fill.pen θ ≤ δ+4e-11 := by
  obtain ⟨S,hs,hv⟩ := he
  obtain ⟨_,hd⟩ := Outer.Rows.Twelve.eligible_data hθ hmax hc hs n
  let U := Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ)
  let A := error 1e-8 5e-11 V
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
  have hl : classical.optimum+Fill.pen θ-1e-11+(0.00045*V^2+g^2/(4/101))-5.6*A*V-1.35*1e-8*V ≤ path classical 44 U S 0 := by
    rw [path,show Outer.along U S 0 = U by funext x; simp [Outer.along]]
    exact hi
  have h₁ := Variation.moving_gram (di:=0.00045) (do':=0) (v₁:=V) (v₂:=0) (dw:=4/10100) hcur (by norm_num) (le_refl (g^2))
    (by rw [show (0.04:ℝ)-4/10100 = 4/101 by norm_num]; linarith only []) hl hs'
  have h₂ : path classical 44 U S 1 = Outer.fittedJ (classical.source.restrict (Icc (-44) 44)) 0.04 S := by
    rw [path,show Outer.along U S 1 = S by ext; simp [Outer.along]]
  replace h₁ := h₁.trans_eq h₂
  have hb := early_budget (A:=A) (V:=V) (n:=N) hV (Real.sq_sqrt (by positivity))
  have h₃ : classical.optimum+Fill.pen θ-1e-11+0.00045*V^2+0*(0:ℝ)^2+4/10100*N^2-5.6*A*V-2*A*N-1.35*1e-8*V ≤
      classical.optimum+δ := h₁.trans hv
  linarith only [h₃,hb]

/-- The premise at the early phases (windows 0,...,29). -/
def EarlyPhase : Prop := ∀ θ x, 0 ≤ θ → θ < 3.355*30/32 → Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ) →
  Moving.Short (delta12 θ x) → ∀ δ, compare12 θ x δ → Fill.pen θ ≤ δ+4e-11

/-- An early window: same tables, weaker margin test. -/
structure EarlyWindow (k : Fin 32) (rows : List (List Int)) : Prop where
  margin : MovingPanels.checkedEarly (own (MovingPanels.twelve k) rows) 8 = true
  table : ∀ θ : ℝ, 3.355*k.val/32 ≤ θ → θ ≤ 3.355*(k.val+1)/32 → ∀ v : Fin 8 → ℝ, Moving.Short v →
    Table classical (own (MovingPanels.twelve k) rows) (arcLambda k) shortSel (shortTrial k θ v)
      θ node12 (mid12 k) 10 125

theorem early_of_windows (hr : ∀ θ, 0 ≤ θ → θ < 3.355*30/32 → EarlyRows θ)
    (h : ∀ k : Fin 32, k.val < 30 → ∃ rows, EarlyWindow k rows) : EarlyPhase := by
  intro θ x h0 h1 hx hv δ he
  obtain ⟨k,hl,hr',_⟩ := cover_twelve (p:=classical) rfl h0 (h1.le.trans (by norm_num [phase]))
  have hk : k.val < 30 := by
    by_contra! hn
    have h31 : (30:ℝ) ≤ k.val := by exact_mod_cast hn
    linarith only [h31,hl,h1]
  obtain ⟨rows,w⟩ := h k hk
  exact early_gap h0 (h1.le.trans (by norm_num)) (Real.sqrt_nonneg _) hx
    (early_credit_own (hr θ h0 h1) hx hv k hl hr' rows w.margin
      (Moving.Matrix.forms12 rfl hv k hl hr' rows (Moving.Matrix.Translate.covers12 rfl hv k hl hr' rows (w.table θ hl hr' _ hv)))) he

/-- E.18 as it stands gives the early rows. -/
theorem early_rows_of_arc (h : ArcData) (h0 : 0 ≤ θ) (h1 : θ < 3.355*30/32) : EarlyRows θ := by
  have ht : θ ∈ Icc (0:ℝ) (phase+0.070) := ⟨h0,h1.le.trans (by norm_num [phase])⟩
  have hs := h.rows θ ht
  have he : arcEta θ ≤ 1e-8 := by unfold arcEta; split <;> norm_num
  have hz : arcZeta θ ^ 2 ≤ (1e-8)^2 := by unfold arcZeta; split <;> norm_num
  exact ⟨by linarith only [h.price ht,eq_6_4_left],⟨hs.gradient.trans he,hs.jumps.trans hz,hs.strip⟩⟩

def LateArc : Prop := ∀ k : Fin 32, 30 ≤ k.val → ∃ rows, ArcWindow k rows

theorem late_credit (hA : ArcData) (h : LateArc) (hx : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ))
    (hv : Moving.Short (delta12 θ x)) (h0 : 3.355*30/32 ≤ θ) (h1 : θ ≤ 3.348) : ∃ n, arc_credit θ x n := by
  obtain ⟨k,hl,hr',hk⟩ : ∃ k : Fin 32, 3.355*k.val/32 ≤ θ ∧ θ ≤ 3.355*(k.val+1)/32 ∧ 30 ≤ k.val := by
    rcases le_total θ (3.355*31/32) with h' | h'
    · refine ⟨30,?_,?_,le_rfl⟩
      · show 3.355*((30:ℕ):ℝ)/32 ≤ θ
        exact_mod_cast h0
      · show θ ≤ 3.355*(((30:ℕ):ℝ)+1)/32
        norm_num at h' ⊢
        linarith only [h']
    · refine ⟨31,?_,?_,by decide⟩
      · show 3.355*((31:ℕ):ℝ)/32 ≤ θ
        exact_mod_cast h'
      · show θ ≤ 3.355*(((31:ℕ):ℝ)+1)/32
        norm_num at h1 ⊢
        linarith only [h1]
  obtain ⟨rows,w⟩ := h k hk
  exact ⟨k,w.credit hA hx hv hl hr'⟩

theorem changed_split (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Travel.Continuation) (hr : actualReads) (hE : EarlyPhase) (hA : ArcData) (hL : LateArc) :
    |θ-phase| < 0.021 ∧ Fill.Align.Changed (template θ (grid ht θ)) θ := by
  have hnear := InnerPaper.Near.TrialGrid.Read.nearest_phase ht ho hr
  have hm := initialMoved ht (Travel.Read.short ht ho hr)
  have hs := Travel.Read.short ht ho hr
  rcases lt_or_ge θ (3.355*30/32) with h' | h'
  · exfalso
    obtain ⟨u,l,hR,hL'⟩ := Travel.Read.shores ht ho g hr
    have h := Travel.Read.first_fill ht ho g hr hR hL'
    have hk : classical.k^2 = 0.04 := by norm_num [classical]
    have hfirst : compare12 θ (initialCuts θ (grid ht θ)) 1.064e-9 :=
      ⟨_,h.eligible,Fill.first_extension h.right h.left h.boundsR h.boundsL (canonical_policy ht) hk rfl⟩
    have hp := hE θ _ ho.2.1 h' hm hs _ hfirst
    have hq := Fill.pen_global ho.2.1 (hnear.trans (by norm_num))
    have hd : (0.12:ℝ) ≤ |θ-phase| := by
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      have : (3.355*30/32:ℝ) ≤ phase-0.12 := by norm_num [phase]
      linarith only [this,h']
    rw [min_eq_right hd] at hq
    linarith only [hp,hq]
  · obtain ⟨_,hi⟩ := late_credit hA hL hm hs h' hnear
    exact InnerPaper.Near.TrialGrid.Read.changed_from_phase ht ho g hr hi

end Wits.Gaussian.V14.Need
end

