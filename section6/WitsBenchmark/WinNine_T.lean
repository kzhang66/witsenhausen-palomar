/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.WinCover
public import WitsBenchmark.WinFinal_T_M

@[expose] public section

/-! The digits from nine windows of E.19: six weak windows on `0 ≤ θ < 3.1846`, one late window on `3.1838 ≤ θ ≤ 3.348`, one wide window
on `|θ-phase| ≤ 0.021`, and the motion window. -/
namespace W19.Cube
set_option autoImplicit false
set_option Elab.async false
open Wits.Gaussian.V14.MovingPanels (own twelve checkedWeak checkedLate)
open Wits.Gaussian.V14.Outer.Debit.Moving (shortSel)
open Wits.Gaussian.V14.Outer.Debit.Moving.Zone (arcInt)
local notation "PanelM" => Wits.Gaussian.V14.MovingPanels.Panel
end W19.Cube

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Merge
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
open Moving.Matrix.Translate (Table node12)
open MovingPanels (own)
open Inward.Jumps Inward.Jumps.Claims
open InnerPaper.Near InnerPaper.Near.TrialGrid
open Need (EarlyRows LateArc WideNear)
set_option maxHeartbeats 17000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ δ : ℝ} {x : Fin 13 → ℝ}

def weak_credit (θ : ℝ) (x : Fin 13 → ℝ) (n : Outer.Rows.Twelve.Panel) (j V : ℝ) : Prop :=
  let U := Outer.Rows.Twelve.piecewise n x (Outer.Arc.argument θ)
  let A := error 1e-8 5e-11 V
  let G := max (TrialCost.score classical 44 U-A) 0
  j+(0.0001*V^2+G^2/(4/101))-5.6*A*V-1.35*1e-8*V ≤ Outer.fittedJ (classical.source.restrict (Icc (-44) 44)) 0.04 U

theorem weak_credit_own (h : EarlyRows θ) (hx : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ))
    (hv : Moving.Short (delta12 θ x)) {s k : Fin 32} (hP : Lifts s k ∧ Scales s k)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) (rows : List (List Int))
    (hc : MovingPanels.checkedWeak (own (MovingPanels.twelve s) rows) 8 = true)
    (hm : Forms classical (own (MovingPanels.twelve s) rows) (arcLambda s) (delta12 θ x)
       (shortTrial s θ (delta12 θ x))) :
    weak_credit θ x s (classical.optimum+Fill.pen θ-1e-11) (total classical (shortCuts θ) (delta12 θ x)) := by
  have hp : classical.σ = 5 := rfl
  have hu := scales_low hp hP.2 hl hr
  have b : Box true (shortCuts θ) (delta12 θ x) := ⟨by decide,fun i => (hu i).1,hv.cap⟩
  obtain ⟨hₗ,hᵣ⟩ := short_range k hl hr
  have h₀ := (short_ends θ).1
  have h₁ := (short_ends θ).2
  have r := short_grid hₗ hᵣ s hv.cap
  have hh := lifts_controls hp hv hP.1 hl hr
  have hL : (0:ℝ) < 44 := by norm_num
  obtain ⟨he,hg,hj',hs⟩ := h.rows.initial hL (fun i => (hv.cap i).trans (by norm_num)) r h₀ h₁
  have R := canonical_rows hp hL r h₀ h₁
  have q := partition r h₀ h₁
  have I := initial hp hL r q (by norm_num : (0:ℝ) ≤ 5e-11) hg hj'
    (fun t ht i x hx => hs t ht i x (by simpa only [q.left,q.right] using! hx))
  let C := shortTrial s θ (delta12 θ x)
  let V := total classical (shortCuts θ) (delta12 θ x)
  let A := error 1e-8 5e-11 V
  let M := MovingPanels.form (MovingPanels.upper (own (MovingPanels.twelve s) rows)) (MovingPanels.magnitude (arcLambda s) (delta12 θ x))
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
  have hw := (weak_panel s rows hc).weight
    (fun i => (hu i).2.1.le) (fun i => (hu i).2.2) (delta12 θ x)
  rw [show (0.04:ℝ)-4/10100 = 4/101 by norm_num] at hw
  have hsum : contribution classical (shortCuts θ) (delta12 θ x) false^2+
      contribution classical (shortCuts θ) (delta12 θ x) true^2 = V^2 := by rw [contribution_sum,hw']
  have hg'' := div_le_div_of_nonneg_right hg' (by norm_num : (0:ℝ) ≤ 4/101)
  have hval : classical.optimum+Fill.pen θ-1e-11 ≤ V13.Flow.fitted C (Central.dens classical) 0.04 0 := h.price.trans he.ge
  rw [show dc true = 1.35 by norm_num [dc]] at hj
  let B := MovingPanels.form (MovingPanels.lower (own (MovingPanels.twelve s) rows)) (MovingPanels.magnitude (arcLambda s) (delta12 θ x))
  let U := Outer.Rows.Twelve.piecewise s x (Outer.Arc.argument θ)
  let F := Outer.fittedJ (mu classical 44) 0.04 U
  have hj₁ : V13.Flow.fitted C (Central.dens classical) 0.04 0+B-5.6*A*V-1.35*1e-8*V ≤ F := hj
  have hw₁ : 0.0001*contribution classical (shortCuts θ) (delta12 θ x) false^2+
      0.0001*contribution classical (shortCuts θ) (delta12 θ x) true^2 ≤ B-M/(4/101) := hw
  have hg₁ : (max (TrialCost.score classical 44 U-A) 0)^2/(4/101) ≤ M/(4/101) := hg''
  show classical.optimum+Fill.pen θ-1e-11+(0.0001*V^2+(max (TrialCost.score classical 44 U-A) 0)^2/(4/101))-
    5.6*A*V-1.35*1e-8*V ≤ F
  linarith only [hval,hj₁,hg₁,hw₁,hsum]

theorem weak_budget {A V n : ℝ} (hV : 0 ≤ V) (hA : A^2 = (1e-8)^2+2.3*(5e-11)^2*V) :
    -2e-11 ≤ 0.0001*V^2+4/10100*n^2-5.6*A*V-2*A*n-1.35*1e-8*V := by
  nlinarith [sq_nonneg (n-2525*A),sq_nonneg (0.000075*V-2.8*A),sq_nonneg (V-0.00028),hV,hA]

theorem weak_gap (hθ : 0 ≤ θ) (hmax : θ ≤ 3.356) {n : Outer.Rows.Twelve.Panel} {V : ℝ} (hV : 0 ≤ V)
    (hc : Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ))
    (hi : weak_credit θ x n (classical.optimum+Fill.pen θ-1e-11) V) (he : compare12 θ x δ) :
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
  have hl : classical.optimum+Fill.pen θ-1e-11+(0.0001*V^2+g^2/(4/101))-5.6*A*V-1.35*1e-8*V ≤ path classical 44 U S 0 := by
    rw [path,show Outer.along U S 0 = U by funext x; simp [Outer.along]]
    exact hi
  have h₁ := Variation.moving_gram (di:=0.0001) (do':=0) (v₁:=V) (v₂:=0) (dw:=4/10100) hcur (by norm_num) (le_refl (g^2))
    (by rw [show (0.04:ℝ)-4/10100 = 4/101 by norm_num]; linarith only []) hl hs'
  have h₂ : path classical 44 U S 1 = Outer.fittedJ (classical.source.restrict (Icc (-44) 44)) 0.04 S := by
    rw [path,show Outer.along U S 1 = S by ext; simp [Outer.along]]
  replace h₁ := h₁.trans_eq h₂
  have hb := weak_budget (A:=A) (V:=V) (n:=N) hV (Real.sq_sqrt (by positivity))
  have h₃ : classical.optimum+Fill.pen θ-1e-11+0.0001*V^2+0*(0:ℝ)^2+4/10100*N^2-5.6*A*V-2*A*N-1.35*1e-8*V ≤
      classical.optimum+δ := h₁.trans hv
  linarith only [h₃,hb]


/-- An arc window `|W θ - m| ≤ w` with the lifts and scales of window `r`. -/
structure SpanWindow (w m W : ℤ) (r : Fin 32) (mar : MovingPanels.Panel → Bool) (rows : List (List Int)) : Prop where
  margin : mar (own (MovingPanels.twelve r) rows) = true
  table : ∀ θ : ℝ, |(W:ℝ)*θ-m| ≤ w → ∀ v : Fin 8 → ℝ, Moving.Short v →
    Table classical (own (MovingPanels.twelve r) rows) (arcLambda r) shortSel (shortTrial r θ v)
      θ node12 θ 10 125
abbrev WeakWindow (A F : ℕ) (r : Fin 32) (rows : List (List Int)) : Prop :=
  SpanWindow (3355*F) (3355*(2*A+F)) 512000 r (fun P => MovingPanels.checkedWeak P 8) rows
abbrev LateWindow (rows : List (List Int)) : Prop := SpanWindow 821 32659 10000 30 (fun P => MovingPanels.checkedLate P 8) rows

/-- The phases below `3.1838` are excluded. -/
def WeakPhase : Prop := ∀ θ x, 0 ≤ θ → θ < 3.1838 → Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ) →
  Moving.Short (delta12 θ x) → ∀ δ, compare12 θ x δ → Fill.pen θ ≤ δ+4e-11

theorem weak_phase (hr : ∀ θ, 0 ≤ θ → θ < 3.1838 → EarlyRows θ)
    (h : ∀ g : Fin 6, ∃ rows, WeakWindow (weak g).1 (weak g).2.1 (weak g).2.2 rows) : WeakPhase := by
  intro θ x h0 h1 hx hv δ he
  have hb : θ ≤ 3.355 := h1.le.trans (by norm_num)
  let j := ⌊θ*256/3.355⌋₊
  have j₁ : (j:ℝ) ≤ θ*256/3.355 := Nat.floor_le (by positivity)
  have j₂ : θ*256/3.355 < j+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by norm_num)] at j₁
  rw [div_lt_iff₀ (by norm_num)] at j₂
  have hj : j < 243 := by
    have : (j:ℝ) < 243 := by linarith only [j₁,h1]
    exact_mod_cast this
  obtain ⟨g,g₁,g₂⟩ := weak_cover j hj
  have hk : j/8 < 32 := by omega
  let k : Fin 32 := ⟨j/8,hk⟩
  have hkv : k.val = j/8 := rfl
  have k₁ : (8:ℝ)*k.val ≤ j := by exact_mod_cast (show 8*k.val ≤ j by omega)
  have k₂ : (j:ℝ)+1 ≤ 8*(k.val+1) := by exact_mod_cast (show j+1 ≤ 8*(k.val+1) by omega)
  have hP := weak_pairs g k (by omega) (by omega)
  obtain ⟨rows,w⟩ := h g
  have hl : 3.355*k.val/32 ≤ θ := by linarith only [k₁,j₁]
  have hr' : θ ≤ 3.355*(k.val+1)/32 := by linarith only [k₂,j₂]
  have a₁ : (((weak g).1:ℕ):ℝ) ≤ j := by exact_mod_cast g₁
  have a₂ : (j:ℝ)+1 ≤ ((weak g).1:ℕ)+((weak g).2.1:ℕ) := by exact_mod_cast g₂
  have hin : |((512000:ℤ):ℝ)*θ-((3355*(2*((weak g).1:ℤ)+((weak g).2.1:ℤ)):ℤ):ℝ)| ≤ ((3355*((weak g).2.1:ℤ):ℤ):ℝ) := by
    push_cast
    rw [abs_le]
    constructor <;> linarith only [a₁,a₂,j₁,j₂]
  exact weak_gap h0 (hb.trans (by norm_num)) (Real.sqrt_nonneg _) hx
    (weak_credit_own (hr θ h0 h1) hx hv hP hl hr' rows w.margin
      (forms12_any rfl hv _ h0 hb rows (w.table θ hin _ hv))) he

/-- E.18 as it stands gives the weak rows. -/
theorem weak_rows_of_arc (h : ArcData) (h0 : 0 ≤ θ) (h1 : θ < 3.1838) : EarlyRows θ := by
  have ht : θ ∈ Icc (0:ℝ) (phase+0.070) := ⟨h0,h1.le.trans (by norm_num [phase])⟩
  have hs := h.rows θ ht
  have he : arcEta θ ≤ 1e-8 := by unfold arcEta; split <;> norm_num
  have hz : arcZeta θ ^ 2 ≤ (1e-8)^2 := by unfold arcZeta; split <;> norm_num
  exact ⟨by linarith only [h.price ht,eq_6_4_left],⟨hs.gradient.trans he,hs.jumps.trans hz,hs.strip⟩⟩

/-- The full arc credit at the late phases. -/
def LateCredit : Prop := ∀ θ x, 3.1838 ≤ θ → θ ≤ 3.348 → Outer.Rows.Twelve.Moved x (Outer.Arc.argument θ) →
  Moving.Short (delta12 θ x) → ∃ n, arc_credit θ x n

theorem LateWindow.credit {rows : List (List Int)} (h : LateWindow rows) (hA : ArcData) : LateCredit := by
  intro θ x h0 h1 hx hv
  have hp : classical.σ = 5 := rfl
  have ha : 0 ≤ θ := by linarith only [h0]
  have hb : θ ≤ 3.355 := by linarith only [h1]
  have hin : |((10000:ℤ):ℝ)*θ-((32659:ℤ):ℝ)| ≤ ((821:ℤ):ℝ) := by
    push_cast
    rw [abs_le]
    constructor <;> linarith only [h0,h1]
  have hm := forms12_any hp hv 30 ha hb rows (h.table θ hin _ hv)
  have ht : θ ∈ Icc (0:ℝ) (phase+0.070) := ⟨ha,hb.trans (by norm_num [phase])⟩
  have g := short_grid ha hb 30 hv.cap
  obtain ⟨he,hg,hj,hs⟩ := (hA.rows θ ht).initial (by norm_num)
    (fun i => (hv.cap i).trans (by norm_num)) g (short_ends θ).1 (short_ends θ).2
  have hq : PathTests classical (own (MovingPanels.twelve 30) rows) shortSel (shortCuts θ) (delta12 θ x)
      (arcLambda 30) (shortTrial 30 θ (delta12 θ x)) (price12 θ) (arcEta θ) (arcZeta θ) := by
    refine ⟨?_,hg,hj,hs,hm⟩
    refine le_trans ?_ ((hA.price ht).trans he.ge)
    unfold TrialGrid.price12
    linarith only [eq_6_4_left]
  have hu := late_scales hp h0 h1
  have hc : Controls classical (shortCuts θ) (delta12 θ x) (shortTrial 30 θ (delta12 θ x)) := by
    rcases le_total θ (3.355*31/32) with h' | h'
    · refine lifts_controls hp hv lifts30_30 ?_ ?_
      · show 3.355*((30:ℕ):ℝ)/32 ≤ θ
        norm_num
        linarith only [h0]
      · show θ ≤ 3.355*(((30:ℕ):ℝ)+1)/32
        norm_num at h' ⊢
        linarith only [h']
    · refine lifts_controls hp hv lifts30_31 ?_ ?_
      · show 3.355*((31:ℕ):ℝ)/32 ≤ θ
        exact_mod_cast h'
      · show θ ≤ 3.355*(((31:ℕ):ℝ)+1)/32
        norm_num
        linarith only [h1]
  have hbx : Box true (shortCuts θ) (delta12 θ x) := ⟨by decide,fun i => (hu i).1,hv.cap⟩
  have H := credit_any hq (L:=44) hp (by norm_num) (by unfold arcZeta;split <;> norm_num) (late_panel 30 rows h.margin) hbx
    (fun i => (hu i).2.1.le) (fun i => (hu i).2.2) g (short_ends θ).1 (short_ends θ).2 hc
  rw [short_signal hx 30,short_contribution,short_contribution] at H
  exact ⟨30,H⟩

/-- The old windows 30 and 31 give the late credit too. -/
theorem late_of_old (hA : ArcData) (h : LateArc) : LateCredit := fun _ _ h0 h1 hx hv =>
  Need.late_credit hA h hx hv (le_trans (by norm_num) h0) h1

theorem changed_weak (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (g : Travel.Continuation) (hr : actualReads) (hE : WeakPhase) (hL : LateCredit) :
    |θ-phase| < 0.021 ∧ Fill.Align.Changed (template θ (grid ht θ)) θ := by
  have hnear := InnerPaper.Near.TrialGrid.Read.nearest_phase ht ho hr
  have hs := Travel.Read.short ht ho hr
  have hm := initialMoved ht hs
  rcases lt_or_ge θ 3.1838 with h' | h'
  · exfalso
    obtain ⟨u,l,hR,hL'⟩ := Travel.Read.shores ht ho g hr
    have h := Travel.Read.first_fill ht ho g hr hR hL'
    have hk : classical.k^2 = 0.04 := by norm_num [classical]
    have hfirst : compare12 θ (initialCuts θ (grid ht θ)) 1.064e-9 :=
      ⟨_,h.eligible,Fill.first_extension h.right h.left h.boundsR h.boundsL (canonical_policy ht) hk rfl⟩
    have hp := hE θ _ ho.2.1 h' hm hs _ hfirst
    have hq := Fill.pen_global ho.2.1 (hnear.trans (by norm_num))
    have hd : (0.1108:ℝ) ≤ min |θ-phase| 0.12 := by
      refine le_min ?_ (by norm_num)
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      have : (3.1838:ℝ) ≤ phase-0.1108 := by norm_num [phase]
      linarith only [this,h']
    have hd' := pow_le_pow_left₀ (by norm_num) hd 2
    linarith only [hp,hq,hd']
  · obtain ⟨_,hi⟩ := hL θ _ h' hnear hm hs
    exact InnerPaper.Near.TrialGrid.Read.changed_from_phase ht ho g hr hi
/-- The wide credit where it is asked for. -/
def WideCredit : Prop := ∀ θ c, |θ-phase| ≤ 0.021 → Fill.Align.Changed c θ → credit13 θ c

theorem actual_weak (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hE : WeakPhase) (hL : LateCredit) (h13 : WideCredit) :
    InnerPaper.Near.Read.ActualRows T θ (grid ht θ) := by
  obtain ⟨hθ,hm⟩ := changed_weak ht ho (fun V hv => ⟨(h V hv).1,hcore V hv,he V hv⟩) hr hE hL
  have w := InnerPaper.Near.TrialGrid.Read.terminal_of_rows h he hr
  have hs := stable_at_grid h hcore he ht ho
  have hd : Fill.WideLift.sharedInterior (template θ (grid ht θ)) (grid ht θ) :=
    fun j hj hj' => template_shared _ _ j (by omega) (by omega)
  have ha := InnerPaper.Near.TrialGrid.Read.actual_setup ht ho h he hr w hθ.le hm (template_shared _ _) hs
  obtain ⟨d,hu⟩ := InnerPaper.Near.TrialGrid.Read.exits_of_kept ht ho h he hr (hθ.le.trans (by norm_num)) hd
    (hm.moved hθ.le) (h13 _ _ hθ.le hm) ha
  exact InnerPaper.Near.Read.actual_of_wide ht ho (InnerPaper.Near.Read.physical_wide_rows hr ht ho d
    (fun k => ⟨InnerPaper.Near.TrialGrid.Read.lower_of_setup hr w ht ho d k,(hu k).le⟩))

theorem comparisons_weak (hr : actualReads) (hE : WeakPhase) (hL : LateCredit)
    (h13 : WideCredit) (hn : Common.Shell.Tight.PureSamples)
    (hz : ∃ rows, Common.Shell.MotionWindow rows) : AllComparisons := by
  have hcore := Wits.Gaussian.V14.Staircase.Central77.canonical_main
  have hturn := turns
  have hy := Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93.later132
  intro T ht θ ho
  have d := InnerPaper.Near.Read.numerics_of_actual_rows hturn hcore hy
    (fun T ht θ ho => InnerPaper.Near.Read.actual_from_five ht ho (five_displacements_reads
      (actual_weak hturn hcore hy hr ht ho hE hL h13))) T ht θ ho
  have hm := Numerics.moved ht d
  have hσ : classical.σ = 5 := by norm_num [classical]
  have hθ : |θ-Outer.Debit.phase| ≤ 0.00026 := d.close
  have h0 := Common.Shell.Tight.nominal10 hn.rational.physical hθ
  have hc := (changed_weak ht ho (fun V hv => ⟨(hturn V hv).1,hcore V hv,hy V hv⟩) hr hE hL).2
  obtain ⟨rows,hw⟩ := hz
  exact comparisons_of_scalar ht d
    (Common.Shell.scalar_motion hσ hθ hm (Common.Shell.at_phase hθ hm h0) (fun _ =>
      Common.Shell.motion_test_suffices hσ hθ (hw.motion hθ hm (local_long hθ hm hc))))

end Wits.Gaussian.V14.Merge
end

