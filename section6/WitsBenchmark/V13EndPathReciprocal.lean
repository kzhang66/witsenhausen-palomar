/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathRatio

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {L : (ℝ × ℝ → ℝ) → ℝ}

theorem positive_mass (h : Data μ U V M) : 0 < μ.real univ :=
  ENNReal.toReal_pos (Measure.measure_univ_pos.mpr h.nonzero).ne' (measure_ne_top _ _)

theorem w_decay (h : Data μ U V M) (a : ℝ) {R : ℝ}
    (hr : ∀ p ∈ squareBox M, |atTime a p| ≤ R) (u v y : ℝ) :
    w μ U V a u v y ≤ (unitFactor / μ.real univ) *
      Real.exp (5*R^2/2+7*(u^2+v^2)/2)*Real.exp (-(y^2)/4) := by
  have hp := positive_mass h
  have hn := norm_pos
  let c := unitFactor * Real.exp (-(5*y^2/8+5*R^2/2))
  have hc : μ.real univ*c ≤ mass μ U V a y := by
    have hi := average_integrable h (F:=bell y a) (by unfold bell gauss atTime;fun_prop)
    rw [←smul_eq_mul,←integral_const]
    refine integral_mono_ae (integrable_const _) hi ?_
    filter_upwards [data_ae h] with x hx
    have hz := pow_le_pow_left₀ (abs_nonneg _) (hr _ hx) 2
    rw [sq_abs] at hz
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hn.le
    linarith only [hz,sq_nonneg (y+4*atTime a (position U V x))]
  rw [w,div_le_iff₀ (mass_pos h a y)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  have he : -((y-u)^2/2) + -((y-v)^2/2) ≤
      (5*R^2/2+7*(u^2+v^2)/2) + (-(y^2)/4) + -(5*y^2/8+5*R^2/2) := by
    linarith only [sq_nonneg (y-8*u),sq_nonneg (y-8*v)]
  have hx := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (sq_nonneg unitFactor)
  simp only [Real.exp_add] at hx
  unfold c gauss
  simp only [Real.exp_add]
  convert hx using 1
  · ring
  · field_simp

theorem decay_integrable {k g : ℝ → ℝ} {B : ℝ} (hk : Continuous k)
    (hd : ∀ y, |k y| ≤ B*Real.exp (-(y^2)/4)) (hg : Growth g) :
    Integrable (fun y => k y*g y) := by
  obtain ⟨hc,C,n,hc',hw⟩ := hg
  have hi := (gaussian_growth n).const_mul (B*C*2^n)
  refine hi.mono' (hk.mul hc).aestronglyMeasurable (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul (hd y) ((hw y).trans (mul_le_mul_of_nonneg_left
    (power_growth n y) hc')) (abs_nonneg _) ((abs_nonneg _).trans (hd y))).trans_eq ?_
  ring

theorem w_integrable (h : Data μ U V M) (a u v : ℝ) {g : ℝ → ℝ} (hg : Growth g) :
    Integrable (fun y => w μ U V a u v y*g y) := by
  obtain ⟨R,_,_,hu⟩ := radius h a
  refine decay_integrable (k:=w μ U V a u v)
    (B:=unitFactor / μ.real univ * Real.exp (5*R^2/2+7*(u^2+v^2)/2))
    (continuous_iff_continuousAt.mpr fun y =>
      (first_weight h a u v y).continuousAt) ?_ hg
  intro y
  rw [abs_of_pos (w_pos h _ _ _ _)]
  exact w_decay h a (hu a (Metric.mem_ball_self zero_lt_one)) u v y

end Wits.Gaussian.V13.FixedPath
