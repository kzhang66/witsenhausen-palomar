/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABSlope
public import WitsBenchmark.V13EndPathYPhysicalCost

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def forceTest : Prop := |force7 0| < 1/10^22 ∧ 2.09e-7 < testedRate
def residualTest : Prop := sumG7 < 1.767/10^30 ∧ codeSumD7 < 2.66/10^32

theorem rate_comparison (hd : PhaseDisk f)
    (he : ∀ θ, |θ-pinned| ≤ 0.000000035 → |force0 θ-f θ| ≤ 1/10^30)
    (ht : |θ-pinned| ≤ 0.000000035) (hs : 2.09e-7 < testedRate)
    (hv : |deriv (fun x => f (sweep x)) (unscale θ)-
      (deriv (deriv phaseCost) θ)*0.000000035| ≤ 1/10^30) :
    2.09e-7 ≤ deriv (deriv phaseCost) θ := by
  have hr := (sweep_back ht).1
  have hf := force_slope hd he hr
  have hl := slope7_bound force7 hr
  rw [testedRate,lt_div_iff₀ (by norm_num : (0:ℝ)<0.000000035)] at hs
  linarith only [(abs_le.mp hv).2,(abs_le.mp hf).1,hl,hs]

theorem curvature_from_samples (hd : PhaseDisk f)
    (he : ∀ θ, |θ-pinned| ≤ 0.000000035 → |force0 θ-f θ| ≤ 1/10^30)
    (hm : ∀ θ, |θ-pinned| ≤ 0.000000035 →
      DifferentiableAt ℝ phaseCost θ ∧ DifferentiableAt ℝ (deriv phaseCost) θ ∧
      |deriv (fun x => f (sweep x)) (unscale θ)-
      (deriv (deriv phaseCost) θ)*0.000000035| ≤ 1/10^30)
    (hj : deriv phaseCost pinned = force0 pinned) (hs : forceTest) :
    phaseCurvature ∧ |deriv phaseCost pinned| ≤ 2e-21 := by
  refine ⟨?_,?_⟩
  · intro θ ht
    obtain ⟨h₁,h₂,hv⟩ := hm θ ht
    exact ⟨h₁,h₂,rate_comparison hd he ht hs.2 hv⟩
  rw [hj]
  exact (center_value hs.1).trans (by norm_num)

end Wits.Gaussian.V13.FixedPath
