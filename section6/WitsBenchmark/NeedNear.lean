/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.ClmReads_T
public import WitsBenchmark.N17Ends
public import Mathlib.Tactic.IntervalCases
public import WitsBenchmark.E19Run_T
public import WitsBenchmark.E19RunAcc
public import WitsBenchmark.BaseRS30_h
public import WitsBenchmark.BaseRS31_h
public import WitsBenchmark.BaseRZ0_h
public import WitsBenchmark.CP57AllSamples_S
public import WitsBenchmark.S2Fam_T
public import WitsBenchmark.E18Join_T
public import WitsBenchmark.E18Static
public import WitsBenchmark.CP86Measured_T
public import Lean.Elab.Command
public import WitsBenchmark.CJPrinted

@[expose] public section

/-! Shortcut 1b. The wide E.18 data (curvature and nodes) are needed only for `|t-phase| ≤ 0.021`, not `0.12`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Need
open Parameters Reference V13.FixedPath Link Remote
open Inward Inward.Reach Inward.Reach.Joint Outer.Debit Outer.Rows.Thirteen
open Trace Gain MatrixProof Outer.Ranking Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Moving Moving.Trial Moving.Zone
open Moving.Matrix.Translate (Table nodeWide midWide coversWide)
open MovingPanels (own)
open Inward.Jumps Inward.Jumps.Claims
open InnerPaper.Near InnerPaper.Near.TrialGrid
set_option maxHeartbeats 17000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {θ : ℝ} {c : Fin 14 → ℝ}

structure WideNear : Prop where
  curvature : ∀ t, |t-phase| ≤ 0.021 → DifferentiableAt ℝ wideCost t ∧
    DifferentiableAt ℝ (deriv wideCost) t ∧ |deriv (deriv wideCost) t - 2.1275e-7| ≤ 9e-9
  edge : |deriv wideCost phase| < 1e-24
  rows : ∀ t, |t-phase| ≤ 0.021 →
    StaticChecks classical 49.4 (Moving.Trial.wide t) Outer.Wide13.cells (Outer.Wide13.argument t)
      longSel (wideCuts t) 3e-12 3e-12

theorem WideNear.of_wide (h : WideData) : WideNear :=
  ⟨fun t ht => h.curvature t (ht.trans (by norm_num)),h.edge,fun t ht => h.rows t (ht.trans (by norm_num))⟩

theorem mono_of {f g : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hp : ∀ t ∈ Icc a b, 0 ≤ g t) : f a ≤ f b :=
  (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hp t (interior_subset ht))) (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

/-- Convexity on the short interval gives the same price. -/
theorem near_price {j : ℝ → ℝ} {d r I a : ℝ} (hr : r ≤ 0.021) (hx : |θ-d| ≤ r)
    (hc : ∀ t, |t-d| ≤ r → DifferentiableAt ℝ j t ∧ DifferentiableAt ℝ (deriv j) t ∧ |deriv (deriv j) t-2.1275e-7| ≤ 9e-9)
    (he : |deriv j d| < 1e-24) (h0 : I-a ≤ j d) (ha : a ≤ 4.32112013e-23) :
    I-4.324e-23+1e-7*(θ-d)^2 ≤ j θ := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  obtain ⟨el,eu⟩ := abs_lt.mp he
  have d1 (t) (ht : |t-d| ≤ r) : HasDerivAt (fun t => deriv j t-2e-7*(t-d)) (deriv (deriv j) t-2e-7) t := by
    have h := (hc t ht).2.1.hasDerivAt.fun_sub (((hasDerivAt_id' t).sub_const d).const_mul (2e-7:ℝ))
    simpa using h
  have p1 (t) (ht : |t-d| ≤ r) : 0 ≤ deriv (deriv j) t-2e-7 := by
    linarith only [(abs_le.mp (hc t ht).2.2).1]
  have d0 (t) (ht : |t-d| ≤ r) (s : ℝ) :
      HasDerivAt (fun t => j t-1e-7*(t-d)^2+s*t) (deriv j t-2e-7*(t-d)+s) t := by
    have h := ((hc t ht).1.hasDerivAt.sub ((((hasDerivAt_id' t).sub_const d).pow 2).const_mul (1e-7:ℝ))).add
      ((hasDerivAt_id' t).const_mul s)
    convert h using 1
    norm_num
    ring
  rcases le_total d θ with h | h
  · have m (t) (ht : t ∈ Icc d θ) : |t-d| ≤ r := abs_le.mpr ⟨by linarith only [ht.1,hx.trans' (abs_nonneg _)],by linarith only [ht.2,hu]⟩
    have q (t) (ht : t ∈ Icc d θ) : -1e-24 ≤ deriv j t-2e-7*(t-d) := by
      have := mono_of ht.1 (fun s hs => d1 s (m s ⟨hs.1,hs.2.trans ht.2⟩)) (fun s hs => p1 s (m s ⟨hs.1,hs.2.trans ht.2⟩))
      simp only [sub_self,mul_zero,sub_zero] at this
      linarith only [this,el]
    have z := mono_of h (fun s hs => d0 s (m s hs) 1e-24) (fun s hs => by linarith only [q s hs])
    simp only [sub_self] at z
    norm_num at z ⊢
    linarith only [z,h0,ha,hu,hr]
  · have m (t) (ht : t ∈ Icc θ d) : |t-d| ≤ r := abs_le.mpr ⟨by linarith only [ht.1,hl],by linarith only [ht.2,hx.trans' (abs_nonneg _)]⟩
    have q (t) (ht : t ∈ Icc θ d) : deriv j t-2e-7*(t-d) ≤ 1e-24 := by
      have := mono_of ht.2 (fun s hs => d1 s (m s ⟨ht.1.trans hs.1,hs.2⟩)) (fun s hs => p1 s (m s ⟨ht.1.trans hs.1,hs.2⟩))
      simp only [sub_self,mul_zero,sub_zero] at this
      linarith only [this,eu]
    have z := mono_of h (f:=fun t => -(j t-1e-7*(t-d)^2+(-1e-24)*t)) (fun s hs => (d0 s (m s hs) (-1e-24)).neg)
      (fun s hs => by linarith only [q s hs])
    simp only [sub_self] at z
    norm_num at z ⊢
    linarith only [z,h0,ha,hl,hr]

theorem near_credit {k : Fin 4} {rows : List (List Int)} (h : WideWindow k rows) (hW : WideNear)
    (hi : Reference.Rule.Block.Half.InteriorArc) (hc : Fill.Align.Changed c θ) (hθ : |θ-phase| ≤ 0.021)
    (hl : phase-0.12+0.06*k.val ≤ θ) (hr : θ ≤ phase-0.12+0.06*(k.val+1)) : credit13 θ c := by
  have hv := changed_speed hc hθ
  have h' : |θ-phase| ≤ 0.12 := hθ.trans (by norm_num)
  obtain ⟨he,hg,hj,hs⟩ := (hW.rows θ hθ).initial (by norm_num) hv.cap
    (wide_grid h' hv.cap) (wide_ends θ).1 (wide_ends θ).2
  have hp := near_price le_rfl hθ hW.curvature hW.edge (I:=benchmark) (a:=benchmark-wideCost phase)
    (by linarith only []) (wide_anchor hi).2.le
  refine wide_credit_own hc hθ k hl hr rows h.margin ⟨?_,hg,hj,hs,Moving.Matrix.formsWide rfl h' hv k rows
    (coversWide rfl h' hv k hl hr rows (h.table θ hl hr _ hv))⟩
  refine le_trans ?_ (hp.trans he.ge)
  linarith only [eq_6_4_left]
end Wits.Gaussian.V14.Need
end
