/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreResidual
public import WitsBenchmark.V14BridgeCorePermitted
public import WitsBenchmark.V13EndPathYDebit
public import WitsBenchmark.V14BridgeConcrete61

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath Link Remote Allocation
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000
variable {θ a d : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ}

/-- Quadratic growth for the actual restricted objective, in the exact
    coordinates used to prove the action bounds. -/
theorem sharp_from_cells (ht : T ∈ classical.canonical) (b : Box θ v) (h : InCells T θ v)
    (hl : EndCell (flipLaw T) (-(hi θ v 0)) a) (hr : EndCell T (lo θ v 12) d)
    (hd : phaseResiduals θ) (hi' : allInclusions θ v) (hs : phaseCurvature)
    (he : |deriv phaseCost pinned| ≤ 2e-21) :
    Rule.centralOpt + Fine.sharp |θ-Arc.pinned| (Arc.Vcost θ (Arc.interior v))
      (Arc.Wcost T θ (Arc.interior v) (Arc.label θ v)) ≤ inside classical TwoPass.D T := by
  have hp := permit_from_cells b h hl hr
  have hx := inner_sharp b.small b.smallV b.first b.pin b.last ht.1.sig hp hd hi' hs he
  rw [central_identity,final_identity,cost_agree ht b,←v_agree,w_agree ht b hp] at hx
  rw [b.interior_eq,same_pin]
  exact hx

theorem sharp_of_cells (ht : T ∈ classical.canonical) (b : Box θ v) (h : Internal T θ v)
    (hl : EndCell (flipLaw T) (-(hi θ v 0)) a) (hr : EndCell T (lo θ v 12) d)
    (hd : phaseResiduals θ) (hi' : allInclusions θ v) (hs : phaseCurvature)
    (he : |deriv phaseCost pinned| ≤ 2e-21) :
    Rule.centralOpt + Fine.sharp |θ-Arc.pinned| (Arc.Vcost θ (Arc.interior v))
      (Arc.Wcost T θ (Arc.interior v) (Arc.label θ v)) ≤ inside classical TwoPass.D T := by
  refine sharp_from_cells ht b ?_ hl hr hd hi' hs he
  intro j hj y hy
  obtain ⟨hf,hc⟩ := branch_limit ht b h hj hy
  exact ⟨hf,hc.trans (by norm_num)⟩

theorem first_radius (ht : T ∈ classical.canonical)
    (hd : benchmark-Rule.centralOpt < 4.32112013e-23)
    (hc : Rule.centralOpt + Fine.sharp |θ-Arc.pinned| (Arc.Vcost θ (Arc.interior v))
      (Arc.Wcost T θ (Arc.interior v) (Arc.label θ v)) ≤ inside classical TwoPass.D T) :
    benchmark-classical.optimum < 4.32139833e-23 ∧
    |θ-Arc.pinned| < 2.034e-8 ∧ radius T θ v ≤ 4.276e-11 := by
  have he := sub_nonneg.mpr ((discard ht.1 TwoPass.mass_D measurableSet_Icc).trans_eq ht.2.1)
  have hu := (sub_pos.mp eq_6_4_left).le
  have hh := TwoPass.ellipsoid hc hd he
  have ha : benchmark-classical.optimum +
      1.045e-7*(|θ-Arc.pinned|-2e-21/(2*1.045e-7))^2 < 4.32139833e-23 := by
    refine lt_of_le_of_lt ?_ (hh.trans_le (by rw [sub_zero]))
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) ha,?_,
    TwoPass.radius hu hc hd he (by norm_num) (by norm_num)⟩
  by_contra! hbad
  linarith only [ha,hu,hbad,sq_nonneg (|θ-Arc.pinned|-2.034e-8)]

end Wits.Gaussian.V14.Inward.Reach
