/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.WinScale

@[expose] public section

/-! One wide window `|θ-phase| ≤ 0.021` with the scales of the old wide window 2. The scales lose one percent (0.89 instead of
0.90), so the margin test asks for 225 and 708 instead of 223 and 700; the credit `credit13` keeps its constants. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.MovingPanels
set_option maxHeartbeats 10000000
set_option maxRecDepth 26000
set_option autoImplicit false

/-- The margin test of the one wide window. -/
def checkedNear (p : Panel) (n : Nat) : Bool := ratioTest p n 125 10000 225 708 (weight p) && boxTest p n

theorem near_bound {n : ℕ} {P : Panel} (h : checkedNear P n = true) (f l v : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hl : ∀ i, 0 ≤ l i) (hs : ∀ i, 0.89*f i ≤ (l i)^2) :
    debit 0.020 0.063 f v ≤ form (lower P) (magnitude l v) - form (upper P) (magnitude l v)/0.032 := by
  simp only [checkedNear,Bool.and_eq_true] at h
  refine le_trans ?_ ((lower_form h.1 h.2 (by decide) (by decide) (magnitude l v)).trans
    (matrix_allowances P _ (fun i => mul_nonneg (hl i) (abs_nonneg _)) (Or.inl ⟨by norm_num,rfl⟩)))
  exact apply_scales hf hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
end Wits.Gaussian.V14.MovingPanels

namespace Wits.Gaussian.V14.Merge
open Outer.Debit Outer.Debit.Moving
open Central Parameters MovingPanels Zone Trial
set_option maxHeartbeats 95000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
variable {p : Parameters} {θ : ℝ}

/-- Bounds of the cut positions on the window, in units of `1e-4`. -/
def near : Fin 11 → ℤ × ℤ := ![(403432,404005),(319457,319990),(241442,241939),(168490,168959),(99414,99861),(32728,33165),(99412,99860),(168489,168957),(241440,241937),(319454,319987),(403430,404003)]

def nearTest (i : Fin 11) : Bool :=
  signed Outer.phaseB 160 (-21) 21 (near i).1 (near i).2 (Outer.Wide13.cuts (Outer.Rows.Thirteen.free i)) &&
  decide (0 ≤ (near i).1 ∧ (near i).2 ≤ 410000 ∧ 0 < wideInt 2 i ∧ 2500*key (near i).1 ≤ (near i).1^2 ∧
    89*39895*1000000000000000*MovingPanels.D^2 < 50000000*(wideInt 2 i)^2*Outer.Gap.Lift.e (key (near i).1))

theorem near_checks : ∀ i, nearTest i = true := by decide +kernel

theorem low_scale_any {q m R : ℤ} {x : ℝ} (hp : p.σ = 5) (hq : 0 < q) (hx : (m:ℝ)/10000 ≤ |x|)
    (hm : 0 ≤ m) (hk : 2500*key m ≤ m^2)
    (hr : q*39895*1000000000000000*MovingPanels.D^2 < 50000000*R^2*Outer.Gap.Lift.e (key m)) :
    (q:ℝ)/100 * dens p x < ((R:ℝ)/MovingPanels.D)^2 := by
  have hk' := (Int.cast_le (R:=ℝ)).mpr hk
  have hm' := (Int.cast_le (R:=ℝ)).mpr hm
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hr' := (Int.cast_lt (R:=ℝ)).mpr hr
  push_cast at hk' hm' hr'
  have hd := D_positive
  have hu := pow_le_pow_left₀ (by positivity) hx 2
  rw [sq_abs] at hu
  have he : (Outer.Gap.Lift.e (key m):ℝ)/1000000000000000 ≤ Real.exp (x^2/50) := by
    refine (Outer.Gap.Lift.down _).trans (Real.exp_le_exp.mpr ?_)
    linarith only [hk',hu]
  have hl : (q:ℝ)/100*0.39895/5 < ((R:ℝ)/MovingPanels.D)^2*((Outer.Gap.Lift.e (key m):ℝ)/1000000000000000) := by
    rw [show ((R:ℝ)/MovingPanels.D)^2*((Outer.Gap.Lift.e (key m):ℝ)/1000000000000000) =
      (R:ℝ)^2*Outer.Gap.Lift.e (key m)/((MovingPanels.D:ℝ)^2*1000000000000000) by rw [div_pow,div_mul_div_comm],
      lt_div_iff₀ (by positivity)]
    linarith only [hr']
  rw [dens_eq hp,neg_div,Real.exp_neg,←div_eq_mul_inv,←mul_div_assoc,div_lt_iff₀ (Real.exp_pos _)]
  refine lt_of_le_of_lt ?_ (hl.trans_le (mul_le_mul_of_nonneg_left he (sq_nonneg _)))
  have := mul_le_mul_of_nonneg_left Outer.Gap.Lift.normal_high.le hq'.le
  linarith only [this]

theorem near_scales (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.021) (i : Fin 11) :
    |wideCuts θ i| ≤ 41 ∧ 0 < wideLambda 2 i ∧ 0.89*dens p (wideCuts θ i) ≤ (wideLambda 2 i)^2 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hθ
  have ht : |Outer.Wide13.argument θ| ≤ Outer.phaseB.value := by
    change |(θ-phase)/0.16| ≤ _
    norm_num [Outer.phaseB,Outer.Axis.value,abs_le]
    constructor <;> linarith only [hl,hr]
  have hx : ((-21:ℤ):ℝ)/((160:ℤ):ℝ) ≤ Outer.Wide13.argument θ := by
    change _ ≤ (θ-phase)/0.16
    norm_num
    linarith only [hl]
  have hy : Outer.Wide13.argument θ ≤ ((21:ℤ):ℝ)/((160:ℤ):ℝ) := by
    change (θ-phase)/0.16 ≤ _
    norm_num
    linarith only [hr]
  have h := near_checks i
  unfold nearTest at h
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hs,hm,hu,hR,hk,hlo⟩ := h
  obtain ⟨h₁,h₂⟩ := signed_sound (by decide) (by norm_num [Outer.phaseB,Outer.Axis.value]) ht (by decide) hx hy hm hs
  have hu' : ((near i).2:ℝ) ≤ 410000 := by exact_mod_cast hu
  have h₃ := low_scale_any hp (by norm_num) h₁ hm hk hlo
  refine ⟨h₂.trans (by linarith only [hu']),div_pos (by exact_mod_cast hR) D_positive,?_⟩
  refine le_trans (le_of_eq ?_) h₃.le
  norm_num
  rfl

/-- `PathTests.credit` for any scale constant `ρ`. -/
theorem credit_any {m n : ℕ} {P : MovingPanels.Panel} {s : Bool} {sel : Fin n → Fin m}
    {C : Fin (m+1) → V13.Flow.Cell} {c v l : Fin n → ℝ} {η ζ L j ρ : ℝ} (h : PathTests p P sel c v l C j η ζ)
    (hp : p.σ = 5) (hL : 0 < L) (hz : 0 ≤ ζ)
    (e : Entry n s P ρ 0.020 0.063 0.008) (b : Box s c v)
    (hl : ∀ i, 0 ≤ l i) (hs : ∀ i, ρ * dens p (c i) ≤ l i^2)
    (r : Grid C sel c v) (h₀ : (C 0).l = -L) (h₁ : (C (Fin.last m)).r = L)
    (hh : Controls p c v C) :
    TrialCost.credit p L (signal C (edges C) 1) j (contribution p c v false)
      (contribution p c v true) (dc s) ζ η := by
  have R := canonical_rows hp hL r h₀ h₁
  have q := partition r h₀ h₁
  have I := initial hp hL r q (by norm_num : (0:ℝ) ≤ 5e-11) h.gradient h.jump
    (fun t ht i x hx => h.strip t ht i x (by simpa only [q.left,q.right] using hx))
  let V := total p c v
  let A := error η 5e-11 V
  let M := form (MovingPanels.upper P) (magnitude l v)
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hv : (∑ i, dens p (c i)*(v i)^2) = V^2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
      mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _))).symm
  have init (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      V13.Flow.fieldNorm C (dens p) t (V13.Flow.Gfield C (dens p) 0.04 0) ≤ A := by
    rw [R.origin t ht]
    refine Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _,?_⟩
    apply extended hp b ht hV hv (R.initial 0 (by norm_num)).integrable_sq
      (R.initial t ht).integrable_sq I.err
    filter_upwards [R.off t ht,I.strip t ht] with x hx hy
    exact ⟨hx,hy⟩
  obtain ⟨hj,hM,hscore⟩ := integrated hp r b hV hv hz I.trace hh init h.gram.1 h.gram.2
  rw [R.cost] at hj
  rw [R.terminal] at hscore
  have hg : max (TrialCost.score p L (signal C (edges C) 1)-A) 0 ≤ Real.sqrt M :=
    max_le (sub_le_iff_le_add'.mpr hscore) (Real.sqrt_nonneg _)
  have hg' := pow_le_pow_left₀ (le_max_right _ _) hg 2
  rw [Real.sq_sqrt hM] at hg'
  have hw := e.weight hl hs v
  rw [show (0.04:ℝ)-0.008 = 0.032 by norm_num] at hw
  change _ ≤ Outer.fittedJ (mu p L) 0.04 (signal C (edges C) 1) at hj
  unfold TrialCost.credit TrialCost.tolerance
  simp only [contribution_sum]
  change j+(0.020*contribution p c v false^2+0.063*contribution p c v true^2+
      (max (TrialCost.score p L (signal C (edges C) 1)-A) 0)^2/0.032)-5.6*A*V-dc s*ζ*V ≤
      Outer.fittedJ (mu p L) 0.04 (signal C (edges C) 1)
  have hg'' := div_le_div_of_nonneg_right hg' (by norm_num : (0:ℝ) ≤ 0.032)
  linarith only [h.value,hj,hg'',hw]

theorem near_panel (rows : List (List Int)) (h : checkedNear (own (thirteen 2) rows) 11 = true) :
    Entry 11 false (own (thirteen 2) rows) 0.89 0.020 0.063 0.008 := by
  refine ⟨rfl,by norm_num,(Entry.wide 2).limit,?_⟩
  rw [show (0.04:ℝ)-0.008 = 0.032 by norm_num]
  exact near_bound h

theorem formsWide_any {v : Fin 11 → ℝ} (hp : p.σ = 5) (hθ : |θ-phase| ≤ 0.12) (hv : Long v) (k : Fin 4)
    (rows : List (List Int))
    (h : Matrix.Translate.Table p (own (thirteen k) rows) (wideLambda k) longSel (wideTrial θ v) (θ-phase)
      Matrix.Translate.nodeWide θ 11 140) :
    Forms p (own (thirteen k) rows) (wideLambda k) v (wideTrial θ v) :=
  Matrix.formsWide hp hθ hv k rows (coversWide_any hp hθ hv k rows h)
end Wits.Gaussian.V14.Merge

namespace Wits.Gaussian.V14.Merge
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
open Moving.Matrix.Translate (Table nodeWide)
open MovingPanels (own)
open Inward.Jumps Inward.Jumps.Claims
open InnerPaper.Near InnerPaper.Near.TrialGrid
open Need (WideNear)
set_option maxHeartbeats 17000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
variable {θ : ℝ} {c : Fin 14 → ℝ}

/-- The one wide window. -/
structure NearWindow (rows : List (List Int)) : Prop where
  margin : MovingPanels.checkedNear (own (MovingPanels.thirteen 2) rows) 11 = true
  table : ∀ θ : ℝ, |θ-phase| ≤ 0.021 → ∀ v : Fin 11 → ℝ, Moving.Long v →
    Table classical (own (MovingPanels.thirteen 2) rows) (wideLambda 2) longSel (wideTrial θ v)
      (θ-phase) nodeWide θ 11 140

theorem NearWindow.credit {rows : List (List Int)} (h : NearWindow rows) (hW : WideNear)
    (hi : Reference.Rule.Block.Half.InteriorArc) (hc : Fill.Align.Changed c θ) (hθ : |θ-phase| ≤ 0.021) :
    credit13 θ c := by
  have hp : classical.σ = 5 := rfl
  have hv := changed_speed hc hθ
  have h' : |θ-phase| ≤ 0.12 := hθ.trans (by norm_num)
  obtain ⟨he,hg,hj,hs⟩ := (hW.rows θ hθ).initial (by norm_num) hv.cap
    (wide_grid h' hv.cap) (wide_ends θ).1 (wide_ends θ).2
  have hq := Need.near_price le_rfl hθ hW.curvature hW.edge (I:=benchmark) (a:=benchmark-wideCost phase)
    (by linarith only []) (wide_anchor hi).2.le
  have ha : PathTests classical (own (MovingPanels.thirteen 2) rows) longSel (wideCuts θ) (Fill.WideLift.diffcut c θ)
      (wideLambda 2) (wideTrial θ (Fill.WideLift.diffcut c θ))
      (classical.optimum-4.324e-23+1e-7*(θ-phase)^2) 3e-12 3e-12 := by
    refine ⟨?_,hg,hj,hs,formsWide_any hp h' hv 2 rows (h.table θ hθ _ hv)⟩
    refine le_trans ?_ (hq.trans he.ge)
    linarith only [eq_6_4_left]
  have hu := near_scales hp hθ
  have hb : Box false (wideCuts θ) (Fill.WideLift.diffcut c θ) := ⟨by decide,fun i => (hu i).1,hv.cap⟩
  have ht := wide_ends θ
  have H := credit_any ha (L:=49.4) hp (by norm_num) (by norm_num) (near_panel rows h.margin) hb
    (fun i => (hu i).2.1.le) (fun i => (hu i).2.2)
    (wide_grid h' hv.cap) ht.1 ht.2 (wide_controls hp h' hv)
  rw [wide_signal (θ:=θ) (hc.moved hθ),wide_contribution,wide_contribution] at H
  rw [show dc false = 1.5 by norm_num [dc]] at H
  exact H
end Wits.Gaussian.V14.Merge
end
