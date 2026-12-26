/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.A61Inputs
public import WitsBenchmark.BpRunS_T
public import WitsBenchmark.CP57AllSamples_S

@[expose] public section

/-! Theorem 6.1 on the soft route from the three numerical inputs, and the statements that the registry version needs. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Split
open Parameters Reference V13.FixedPath Link Remote Inward Inward.Reach Inward.Reach.Joint Outer.Debit Moving Moving.Trial
open Inward.Jumps Inward.Jumps.Claims
open InnerPaper.Near InnerPaper.Near.TrialGrid
open Need (WideSoft LateArc)
set_option maxHeartbeats 17000000
set_option maxRecDepth 60000
set_option Elab.async false
set_option autoImplicit false
/-- the derivative at the pin, from the force test -/
theorem center_slope : |deriv phaseCost pinned| ≤ 2e-21 :=
  (Bp.S.facts_phase Bp.S.facts (θ:=pinned) (by norm_num)).2.1
theorem soft_of_rows (h : WideRows) : WideSoft :=
  ⟨h.1,Need.soft_slope center_slope Common.Shell.Tight.nominal_verified,h.2⟩
theorem comparisons_inputs (h17 : E17Reads) (h18 : E18Rows) (h19 : E19Windows) : AllComparisons := by
  obtain ⟨hP,hS,hR,hw⟩ := h18
  obtain ⟨hE,hL,⟨rows,w⟩,hz⟩ := h19
  have hW : WideSoft := soft_of_rows hw
  exact comparisons_split h17 (early_out le_rfl hP hR fun _ a b => loose_of_weak hE a b)
    (late_of_old (by unfold cut; norm_num) hP hS hL)
    (fun θ c hθ hc => w.credit_soft hW Reference.Rule.Block.interior_realized hc hθ) Common.Shell.Tight.nominal_verified hz
/-- The geometry of every optimal signal; the bridge to the registry statement uses only this. -/
theorem prior_inputs (h17 : E17Reads) (h18 : E18Rows) (h19 : E19Windows) : PriorGeometryAndRows :=
  geometry_of_all (comparisons_inputs h17 h18 h19)
variable {S h : ℝ → ℝ}
/-- **Theorem 6.1**, the statement of `Final.theorem61`, from the three numerical inputs. -/
theorem theorem61_inputs (h17 : E17Reads) (h18 : E18Rows) (h19 : E19Windows)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    (∃ U ∈ classical.canonical, S =ᵐ[classical.source] U ∧ (∃ d, ClosedSix U d) ∧
      ∀ s, Set.ncard {x : ℝ | mirror s x ∈ Gain.jumps U ∧ x ∈ Ioc (0:ℝ) 49.4} = 6) ∧
    0 < benchmark - classical.optimum ∧ benchmark - classical.optimum < 9.82e-26 ∧
    rms classical.source (fun x => (I94 x-x)-(S x-x)) < 1.3e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (S w.1+w.2)) < 1.7e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) -
        classical.fit S (I94 w.1+w.2)) < 1.34e-7 ∧
    Admissible classical.source I94 h ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) - h (S w.1+w.2)) < 1.32e-4 ∧
    rms Reference.law (fun w => classical.fit I94 (I94 w.1+w.2) - h (I94 w.1+w.2)) < 1.34e-7 ∧
    classical.act I94 (classical.fit I94) S h < 1.32e-4 ∧
    0.166922310095540647682618169 < classical.optimum ∧
    classical.optimum < 0.166922310095540647682618269 ∧
    ⌊classical.optimum*10^24+1/2⌋ = 166922310095540647682618 ∧
    |classical.optimum-0.166922310095540647682618| < 5e-25 :=
  sharp_of_prior (prior_inputs h17 h18 h19) S h hs hp
end Wits.Gaussian.V14.Split
end
