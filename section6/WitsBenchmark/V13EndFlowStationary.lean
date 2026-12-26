/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowCoordinates
public import Wits.Smoothing

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem row_deriv {b : ℝ → ℝ} {L : ℝ} (hb : Continuous b) (hl : 0 ≤ L)
    (hg : ∀ y, |b y| ≤ 2*|y|+L) (K x v : ℝ) :
    HasDerivAt (rowPrice K b x) (2*rowSlope K b x v) v := by
  have he : rowPrice K b x = fun u => K*(u-x)^2 + Wits.Gaussian.R b u := by
    funext u
    rw [rowPrice,translated u hb.measurable]
    simp only [gauss_eq]
  rw [he]
  have h₁ := ((((hasDerivAt_id' v).sub_const x).pow 2).const_mul K)
  have h₂ := risk_derivative hb hl hg v
  have hid : unitFactor * (∫ y, riskD b v y) =
      2*(∫ y, (v-b y)*(1+(v-b y)*(y-v)/2)*gauss (y-v)) := by
    rw [←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [riskD,W,gauss,neg_div]
    ring
  rw [hid] at h₂
  convert h₁.add h₂ using 1
  unfold rowSlope
  ring

theorem row_gradient [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (K x v : ℝ) :
    HasDerivAt (rowPrice K (postAt C f t) x) (2*rowSlope K (postAt C f t) x v) v := by
  obtain ⟨B,_,hd,hh⟩ := nearby C hf hs
  have h := hh t (Metric.mem_ball_self hd)
  exact row_deriv (posterior_continuous hf hp hs) (zero_le_one.trans h.large)
    (fun y => (receiver_bound hf hp h y).trans (le_add_of_nonneg_left (by positivity))) _ _ _

end Wits.Gaussian.V13.Flow
