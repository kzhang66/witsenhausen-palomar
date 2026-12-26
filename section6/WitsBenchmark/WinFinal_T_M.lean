/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.WinTable_T

@[expose] public section

/-! ### WinFinal_T -/
section
/-! The digits from the merged windows of E.19: seven weak arc windows for the old windows 0 to 29, the old windows 30 and 31, one wide
window for the old windows 1 and 2 (0 and 3 are not needed), and the motion window. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Merge
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
open Inward.Jumps Inward.Jumps.Claims
open InnerPaper.Near InnerPaper.Near.TrialGrid
open Need (WideNear EarlyRows EarlyPhase LateArc)
set_option maxHeartbeats 17000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ : ℝ}

/-- The wide credit where it is asked for. -/
def NearCredit : Prop := ∀ θ c, |θ-phase| ≤ 0.021 → Fill.Align.Changed c θ → credit13 θ c

theorem actual_merged (h : Orientations classical)
    (hcore : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hr : actualReads) (ht : T ∈ classical.canonical) (ho : oriented T θ)
    (hE : EarlyPhase) (hA : ArcData) (hL : LateArc) (h13 : NearCredit) :
    InnerPaper.Near.Read.ActualRows T θ (grid ht θ) := by
  obtain ⟨hθ,hm⟩ := Need.changed_split ht ho (fun V hv => ⟨(h V hv).1,hcore V hv,he V hv⟩) hr hE hA hL
  have w := InnerPaper.Near.TrialGrid.Read.terminal_of_rows h he hr
  have hs := stable_at_grid h hcore he ht ho
  have hd : Fill.WideLift.sharedInterior (template θ (grid ht θ)) (grid ht θ) :=
    fun j hj hj' => template_shared _ _ j (by omega) (by omega)
  have ha := InnerPaper.Near.TrialGrid.Read.actual_setup ht ho h he hr w hθ.le hm (template_shared _ _) hs
  obtain ⟨d,hu⟩ := InnerPaper.Near.TrialGrid.Read.exits_of_kept ht ho h he hr (hθ.le.trans (by norm_num)) hd
    (hm.moved hθ.le) (h13 _ _ hθ.le hm) ha
  exact InnerPaper.Near.Read.actual_of_wide ht ho (InnerPaper.Near.Read.physical_wide_rows hr ht ho d
    (fun k => ⟨InnerPaper.Near.TrialGrid.Read.lower_of_setup hr w ht ho d k,(hu k).le⟩))

theorem comparisons_merged (hr : actualReads) (hE : EarlyPhase) (hA : ArcData) (hL : LateArc)
    (h13 : NearCredit) (hn : Common.Shell.Tight.PureSamples)
    (hz : ∃ rows, Common.Shell.MotionWindow rows) : AllComparisons := by
  have hcore := Wits.Gaussian.V14.Staircase.Central77.canonical_main
  have hturn := turns
  have hy := Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93.later132
  intro T ht θ ho
  have d := InnerPaper.Near.Read.numerics_of_actual_rows hturn hcore hy
    (fun T ht θ ho => InnerPaper.Near.Read.actual_from_five ht ho (five_displacements_reads
      (actual_merged hturn hcore hy hr ht ho hE hA hL h13))) T ht θ ho
  have hm := Numerics.moved ht d
  have hσ : classical.σ = 5 := by norm_num [classical]
  have hθ : |θ-Outer.Debit.phase| ≤ 0.00026 := d.close
  have h0 := Common.Shell.Tight.nominal10 hn.rational.physical hθ
  have hc := (Need.changed_split ht ho (fun V hv => ⟨(hturn V hv).1,hcore V hv,hy V hv⟩) hr hE hA hL).2
  obtain ⟨rows,hw⟩ := hz
  exact comparisons_of_scalar ht d
    (Common.Shell.scalar_motion hσ hθ hm (Common.Shell.at_phase hθ hm h0) (fun _ =>
      Common.Shell.motion_test_suffices hσ hθ (hw.motion hθ hm (local_long hθ hm hc))))

end Wits.Gaussian.V14.Merge
end
end

/-! ### WinRange_T -/
section
/-! Arc windows of any length and place. A window is given by integers `w m W` and is the phase interval `|W θ - m| ≤ w`; it keeps the
lift matrix and the scales of one old window `r`. The weak windows cover `0 ≤ θ < 3.1838`, one late window covers `3.1838 ≤ θ ≤ 3.348`. -/
namespace W19.Table
set_option autoImplicit false
set_option Elab.async false
open Wits.Gaussian.V14.Outer (Arc.cuts Arc.cells Rows.Twelve.matrix Rows.Twelve.velocity)
open Wits.Gaussian.V14.Outer.Debit.Moving (shortSel)
/-- The table is the one of the 12-cell family on `|W θ - m| ≤ w`, with the lifts of window `r`. -/
noncomputable def spanOK (T : Table) (w m W : ℤ) (r : Fin 32) : Bool :=
  T.holds Arc.cuts Arc.cells shortSel (Rows.Twelve.matrix r) && Nat.beq T.lexp 87 &&
  T.capOK Rows.Twelve.velocity &&
  T.windowOK w W m W (2*w*10^17) (W*phaseZ) (2*m*10^17-W*phaseZ) (W*phaseZ)
/-- The interval is not empty and lies in `[0,3.355]`. -/
def spanIn (w m W : ℤ) : Bool := decide (0 < W ∧ 0 < w ∧ w ≤ m ∧ 1000*(m+w) ≤ 3355*W)
end W19.Table

namespace W19.Cube
open Finset
set_option autoImplicit false
set_option Elab.async false
open Wits.Gaussian (Parameters)
open Wits.Gaussian.V14.Outer (Arc.cuts Arc.cells Arc.argument Rows.Twelve.matrix)
open Wits.Gaussian.V14.Outer.Debit (phase)
open Wits.Gaussian.V14.Outer.Debit.Moving (shortSel Short)
open Wits.Gaussian.V14.Outer.Debit.Moving.Trial (shortTrial short_grid)
open Wits.Gaussian.V14.Outer.Debit.Moving.Zone (qentry arcInt arcLambda extraction twelve_register)
open W19.Table (fam holds_ok cap_ok window_ok phaseZ phaseZ_eq spanIn)
local notation "PanelM" => Wits.Gaussian.V14.MovingPanels.Panel
local notation "PTable" => Wits.Gaussian.V14.Outer.Debit.Moving.Matrix.Translate.Table

theorem span_range {w m W : ℤ} (h : spanIn w m W = true) {θ : ℝ} (hθ : |(W:ℝ)*θ-m| ≤ w) : 0 ≤ θ ∧ θ ≤ 3.355 := by
  unfold spanIn at h
  obtain ⟨h₁,-,h₃,h₄⟩ := of_decide_eq_true h
  have h₁' : (0:ℝ) < W := by exact_mod_cast h₁
  have h₃' : (w:ℝ) ≤ m := by exact_mod_cast h₃
  have h₄' : 1000*((m:ℝ)+w) ≤ 3355*W := by exact_mod_cast h₄
  obtain ⟨hl,hr⟩ := abs_le.mp hθ
  constructor
  · by_contra! hn
    have := mul_neg_of_pos_of_neg h₁' hn
    linarith only [this,hl,h₃']
  · by_contra! hn
    have := mul_lt_mul_of_pos_left hn h₁'
    linarith only [this,hr,h₄']

section
variable {p : Parameters} {T : Table} {P : Panel} {P' : PanelM} {segs : List Seg} {Ts : List Total}
  {sacc : ℕ → ℕ → List Q × ℕ × ℕ} {pacc : ℕ → Bool → ℕ → Q × ℕ} {gacc : ℕ → Bool → Q × ℕ}
  {LI : ℕ → ℕ → ℤ} {lam : ℕ → ℕ} {Z : ℕ → List Rec.Site} {wlo whi : ℕ → ℕ} {RL : ℕ → ℕ → ℤ}

end
end W19.Cube

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.MovingPanels
set_option maxHeartbeats 10000000
set_option maxRecDepth 26000
set_option autoImplicit false
/-- The weak margin test: only positivity with a small diagonal, `4/101` for the curvature. -/
def checkedWeak (p : Panel) (n : Nat) : Bool := ratioTest p n 101 10000 2 2 (weight p) && boxTest p n
/-- The margin test of the late window. -/
def checkedLate (p : Panel) (n : Nat) : Bool := ratioTest p n 125 10000 242 760 (weight p) && boxTest p n

theorem weak_bound {n : ℕ} {P : Panel} (h : checkedWeak P n = true) (f l v : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hl : ∀ i, 0 ≤ l i) (hs : ∀ i, 0.54*f i ≤ (l i)^2) :
    debit 0.0001 0.0001 f v ≤ form (lower P) (magnitude l v) - form (upper P) (magnitude l v)/(4/101) := by
  simp only [checkedWeak,Bool.and_eq_true] at h
  refine le_trans ?_ ((lower_form h.1 h.2 (by decide) (by decide) (magnitude l v)).trans
    (early_form P _ (fun i => mul_nonneg (hl i) (abs_nonneg _))))
  exact apply_scales hf hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem late_bound {n : ℕ} {P : Panel} (h : checkedLate P n = true) (f l v : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hl : ∀ i, 0 ≤ l i) (hs : ∀ i, 0.829*f i ≤ (l i)^2) :
    debit 0.020 0.063 f v ≤ form (lower P) (magnitude l v) - form (upper P) (magnitude l v)/0.032 := by
  simp only [checkedLate,Bool.and_eq_true] at h
  refine le_trans ?_ ((lower_form h.1 h.2 (by decide) (by decide) (magnitude l v)).trans
    (matrix_allowances P _ (fun i => mul_nonneg (hl i) (abs_nonneg _)) (Or.inl ⟨by norm_num,rfl⟩)))
  exact apply_scales hf hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
end Wits.Gaussian.V14.MovingPanels

namespace Wits.Gaussian.V14.Merge
open Outer.Debit Outer.Debit.Moving
open Central Parameters MovingPanels Trial Zone Layer
set_option maxHeartbeats 95000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {θ : ℝ}

/-- The lift matrix of window `r` keeps the lift bound at the phases of window `k`. -/
def Lifts (r k : Fin 32) : Prop := ∃ base extra, rowTest (hybridChart r k) (hybridBook k base extra) ∧
    priceTest (hybridChart r k) (hybridBook k base extra)
/-- The scale of `r` is not much smaller than that of `k`. -/
def Scales (r k : Fin 32) : Prop := ∀ i, 0 < arcInt r i ∧ 60*(arcInt k i)^2 ≤ 100*(arcInt r i)^2

theorem lifts_controls (hp : p.σ = 5) {v : Fin 8 → ℝ} (hv : Short v) {r k : Fin 32} (h : Lifts r k)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) :
    Controls p (shortCuts θ) v (shortTrial r θ v) := by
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
  obtain ⟨base,extra,hr',hp'⟩ := h
  have e := arc_scales hp k hl hr
  refine controls (L:=44) hp (by norm_num) (hybrid_entry r k) g g'.1 g'.2
    (fun j => (e j).2.1) (fun j => (e j).2.2.2) (fun i => twelve_shift r i v) ?_
  intro t ht'
  exact combined (F:=hybridChart r k) (B:=hybridBook k base extra) hp ht' hr' hp' hb' hc
    (by change 0 < Outer.phaseA.d; decide)
    (by change 1 ≤ Outer.phaseA.value; norm_num [Outer.phaseA,Outer.Axis.value]) ht
    (by change (0:ℤ) < Zone.den; decide) hx hy hv g b

theorem scales_low (hp : p.σ = 5) {r k : Fin 32} (h : Scales r k)
    (hl : 3.355*k.val/32 ≤ θ) (hr : θ ≤ 3.355*(k.val+1)/32) (i : Fin 8) :
    |shortCuts θ i| ≤ 33 ∧ 0 < arcLambda r i ∧ 0.54*dens p (shortCuts θ i) ≤ (arcLambda r i)^2 := by
  obtain ⟨h₁,h₂,h₃,-⟩ := arc_scales hp k hl hr i
  obtain ⟨q,s⟩ := h i
  have hD := D_positive
  have q' : (0:ℝ) < arcInt r i := by exact_mod_cast q
  have s' : 60*((arcInt k i:ℤ):ℝ)^2 ≤ 100*((arcInt r i:ℤ):ℝ)^2 := by exact_mod_cast s
  have hh : 0.60*(arcLambda k i)^2 ≤ (arcLambda r i)^2 := by
    unfold arcLambda
    rw [div_pow,div_pow,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [s']) (by positivity)
  refine ⟨h₁,div_pos q' hD,?_⟩
  change 0.90*dens p (shortCuts θ i) < _ at h₃
  linarith only [h₃,hh]

/-- Bounds of the cut positions on the late window, in units of `1e-4`. -/
def late : Fin 8 → ℤ × ℤ := ![(240864,242999),(167978,169948),(98969,100798),(32351,34070),(98449,100188),(167437,169303),(240288,242307),(318200,320386)]
def lateTest (i : Fin 8) : Bool :=
  signed Outer.phaseA 329462462351828166 (636760000000000000-329462462351828166) (669600000000000000-329462462351828166)
    (late i).1 (late i).2 (Outer.Arc.cuts (Outer.Rows.Twelve.free i)) &&
  decide (0 ≤ (late i).1 ∧ (late i).2 ≤ 330000 ∧ 0 < arcInt 30 i ∧ 2500*key (late i).1 ≤ (late i).1^2 ∧
    829*39895*1000000000000000*MovingPanels.D^2 < 500000000*(arcInt 30 i)^2*Outer.Gap.Lift.e (key (late i).1))
theorem late_checks : ∀ i, lateTest i = true := by decide +kernel

theorem low_scale_mil {m R : ℤ} {x : ℝ} (hp : p.σ = 5) (hx : (m:ℝ)/10000 ≤ |x|) (hm : 0 ≤ m) (hk : 2500*key m ≤ m^2)
    (hr : 829*39895*1000000000000000*MovingPanels.D^2 < 500000000*R^2*Outer.Gap.Lift.e (key m)) :
    0.829 * dens p x < ((R:ℝ)/MovingPanels.D)^2 := by
  have hk' := (Int.cast_le (R:=ℝ)).mpr hk
  have hm' := (Int.cast_le (R:=ℝ)).mpr hm
  have hr' := (Int.cast_lt (R:=ℝ)).mpr hr
  push_cast at hk' hm' hr'
  have hd := D_positive
  have hu := pow_le_pow_left₀ (by positivity) hx 2
  rw [sq_abs] at hu
  have he : (Outer.Gap.Lift.e (key m):ℝ)/1000000000000000 ≤ Real.exp (x^2/50) := by
    refine (Outer.Gap.Lift.down _).trans (Real.exp_le_exp.mpr ?_)
    linarith only [hk',hu]
  have hl : 0.829*0.39895/5 < ((R:ℝ)/MovingPanels.D)^2*((Outer.Gap.Lift.e (key m):ℝ)/1000000000000000) := by
    rw [show ((R:ℝ)/MovingPanels.D)^2*((Outer.Gap.Lift.e (key m):ℝ)/1000000000000000) =
      (R:ℝ)^2*Outer.Gap.Lift.e (key m)/((MovingPanels.D:ℝ)^2*1000000000000000) by rw [div_pow,div_mul_div_comm],
      lt_div_iff₀ (by positivity)]
    linarith only [hr']
  rw [dens_eq hp,neg_div,Real.exp_neg,←div_eq_mul_inv,←mul_div_assoc,div_lt_iff₀ (Real.exp_pos _)]
  exact lt_of_le_of_lt (by linarith only [Outer.Gap.Lift.normal_high])
    (hl.trans_le (mul_le_mul_of_nonneg_left he (sq_nonneg _)))

theorem late_scales (hp : p.σ = 5) (hl : 3.1838 ≤ θ) (hr : θ ≤ 3.348) (i : Fin 8) :
    |shortCuts θ i| ≤ 33 ∧ 0 < arcLambda 30 i ∧ 0.829*dens p (shortCuts θ i) ≤ (arcLambda 30 i)^2 := by
  have ht : |Outer.Arc.argument θ| ≤ Outer.phaseA.value :=
    Outer.phase_ellipse (by linarith only [hl]) (hr.trans (by norm_num))
  have hx : ((636760000000000000-329462462351828166:ℤ):ℝ)/((329462462351828166:ℤ):ℝ) ≤ Outer.Arc.argument θ := by
    unfold Outer.Arc.argument
    push_cast
    norm_num
    linarith only [hl]
  have hy : Outer.Arc.argument θ ≤ ((669600000000000000-329462462351828166:ℤ):ℝ)/((329462462351828166:ℤ):ℝ) := by
    unfold Outer.Arc.argument
    push_cast
    norm_num
    linarith only [hr]
  have h := late_checks i
  unfold lateTest at h
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hs,hm,hu,hR,hk,hlo⟩ := h
  obtain ⟨h₁,h₂⟩ := signed_sound (by decide) (by norm_num [Outer.phaseA,Outer.Axis.value]) ht (by decide) hx hy hm hs
  have hu' : ((late i).2:ℝ) ≤ 330000 := by exact_mod_cast hu
  have h₃ := low_scale_mil hp h₁ hm hk hlo
  exact ⟨h₂.trans (by linarith only [hu']),div_pos (by exact_mod_cast hR) D_positive,h₃.le⟩

theorem weak_panel (r : Fin 32) (rows : List (List Int)) (h : checkedWeak (own (twelve r) rows) 8 = true) :
    Entry 8 true (own (twelve r) rows) 0.54 0.0001 0.0001 (4/10100) := by
  refine ⟨rfl,by norm_num,(Entry.twelve r).limit,?_⟩
  rw [show (0.04:ℝ)-4/10100 = 4/101 by norm_num]
  exact weak_bound h
theorem late_panel (r : Fin 32) (rows : List (List Int)) (h : checkedLate (own (twelve r) rows) 8 = true) :
    Entry 8 true (own (twelve r) rows) 0.829 0.020 0.063 0.008 := by
  refine ⟨rfl,by norm_num,(Entry.twelve r).limit,?_⟩
  rw [show (0.04:ℝ)-0.008 = 0.032 by norm_num]
  exact late_bound h
end Wits.Gaussian.V14.Merge
end
end
