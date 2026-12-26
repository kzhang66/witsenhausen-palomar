/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14Bounds_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open Trace Packet
variable {p : Parameters} {T : ℝ → ℝ} {g u z z₀ p₀ A F w r : ℝ}

def integrand14 (g p z₀ z : ℝ) :=
  φ 0 z * barrier (Trace.trial g p z₀ z) (-z)^2

def rect14 (g p z₀ a b : ℝ) :=
  φ 0 a * barrier (Trace.trial g p z₀ b) (-b)^2

theorem rect_point {a b : ℝ} (hg : 0 < g) (hp : 0 < p₀)
    (hb : b < 0) (hz : z ∈ Icc a b) :
    rect14 g p₀ z₀ a b ≤ integrand14 g p₀ z₀ z :=
  mul_le_mul (phi_increasing hz.1 (hz.2.trans hb.le))
    (pow_le_pow_left₀ (le_max_right _ _) (trial_antitone hg hp hz.2 hb) 2)
    (sq_nonneg _) (phi_pos _ _).le

theorem integrable_cell {a b : ℝ} (hp : 0 < p₀) (hab : a ≤ b) (hb : b < 0) :
    IntervalIntegrable (integrand14 g p₀ z₀) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  have hn : ∀ z ∈ Icc a b, (0.734:ℝ)*(-z) ≠ 0 :=
    fun z hz => by linarith [hz.2]
  have hc : ContinuousOn (Trace.trial g p₀ z₀) (Icc a b) :=
    continuousOn_const.div (by fun_prop) (fun z _ => by positivity)
  unfold integrand14 barrier φ gaussianPDFReal
  fun_prop (disch := exact hn)

theorem rect_bound {a b : ℝ} (hg : 0 < g) (hp : 0 < p₀)
    (hab : a ≤ b) (hb : b < 0) :
    (b-a)*rect14 g p₀ z₀ a b ≤ ∫ z in a..b, integrand14 g p₀ z₀ z := by
  rw [←smul_eq_mul,←intervalIntegral.integral_const]
  exact intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (integrable_cell hp hab hb) (fun _ => rect_point hg hp hb)

end Wits.Gaussian.V14
