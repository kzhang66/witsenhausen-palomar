/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathDiameter

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

def cumulant (μ : Measure Ω) (U V : Ω → ℝ) (a c x : ℝ) :=
  Real.log (mass μ U V a (c+x)) + x^2/2 - Real.log (mass μ U V a c)

def generating (μ : Measure Ω) (U V : Ω → ℝ) (a c x : ℝ) :=
  expect μ U V a c (fun p => Real.exp (x*(-p.1)))

theorem likelihood_ratio (h : Data μ U V M) (a c x : ℝ) :
    generating μ U V a c x = Real.exp (cumulant μ U V a c x) := by
  have he : raw μ U V a c (fun p => Real.exp (x*(-p.1))) =
      mass μ U V a (c+x)*Real.exp (x^2/2) := by
    unfold raw mass avg
    rw [←integral_mul_const]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [bell,gauss]
    rw [mul_left_comm,←mul_assoc, mul_assoc unitFactor,←Real.exp_add,
      mul_assoc unitFactor,←Real.exp_add]
    congr 2
    ring
  unfold generating expect cumulant
  rw [he,Real.exp_sub,Real.exp_add,Real.exp_log (mass_pos h _ _),Real.exp_log (mass_pos h _ _)]

theorem cumulant_derivative (h : Data μ U V M) (a c x : ℝ) :
    HasDerivAt (cumulant μ U V a c) (post μ U V a (c+x)-c) x := by
  have hm := mass_pos h a (c+x)
  have he := ((mass_diff h a (c+x)).log hm.ne').comp x ((hasDerivAt_id' x).const_add c)
  refine HasDerivAt.congr_deriv ((he.add (((hasDerivAt_id' x).pow 2).div_const 2)).sub_const
    (Real.log (mass μ U V a c))) ?_
  rw [noise_eq h]
  field_simp
  ring

theorem variance_log (h : Data μ U V M) (a c x : ℝ) :
    HasDerivAt (deriv (fun t => Real.log (generating μ U V a c t)))
      (variance μ U V a (c+x)) x := by
  have he : (fun t => Real.log (generating μ U V a c t)) = cumulant μ U V a c := by
    funext t;rw [likelihood_ratio h,Real.log_exp]
  rw [he,show deriv (cumulant μ U V a c) = fun t => post μ U V a (c+t)-c
    from funext fun t => (cumulant_derivative h a c t).deriv]
  simpa [Function.comp_def] using
    ((observation_derivative h a (c+x)).comp x ((hasDerivAt_id' x).const_add c)).sub_const c

end Wits.Gaussian.V13.FixedPath
