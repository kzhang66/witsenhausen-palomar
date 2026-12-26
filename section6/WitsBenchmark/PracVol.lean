/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.WideMeas
public import WitsBenchmark.PracStepPair
public import WitsBenchmark.PracDiffLaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

theorem fract_meas : Measurable (Int.fract : ℝ → ℝ) := measurable_id.sub Wide.floor_real
attribute [local fun_prop] fract_meas

def pairDiff (w : ℝ) (v : ℝ × ℝ) (t : ℝ) :=
  (wave (v.1/w) t-wave (v.2/w) t)^2
def sqWave (w x t : ℝ) := wave (x/w) t^2

theorem sq_bound (w x t : ℝ) : |sqWave w x t| ≤ 1 := by
  unfold sqWave
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) (wave_bound _ _) 2).trans (by norm_num)

theorem pair_bound (w : ℝ) (v : ℝ × ℝ) (t : ℝ) : |pairDiff w v t| ≤ 1 := by
  have h : |wave (v.1/w) t-wave (v.2/w) t| ≤ 1 :=
    (abs_sub _ _).trans (by linarith only [wave_bound (v.1/w) t,wave_bound (v.2/w) t])
  unfold pairDiff
  rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) h

theorem pair_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (w : ℝ) :
    Integrable (Function.uncurry (pairDiff w)) ((μ.prod μ).prod uniform) := by
  apply (integrable_const (1:ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry pairDiff wave
    fun_prop
  filter_upwards with z
  exact (Real.norm_eq_abs _).le.trans (pair_bound w z.1 z.2)

theorem sq_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (w : ℝ) :
    Integrable (Function.uncurry (sqWave w)) (μ.prod uniform) := by
  apply (integrable_const (1:ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry sqWave wave
    fun_prop
  filter_upwards with z
  exact (Real.norm_eq_abs _).le.trans (sq_bound w z.1 z.2)

theorem pair_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] (w t : ℝ) :
    (∫ v, pairDiff w v t ∂(μ.prod μ)) ≤ 2*(∫ x, sqWave w x t ∂μ) := by
  let f := fun x => wave (x/w) t
  have hi : Integrable f μ := by
    apply (integrable_const (1/2:ℝ)).mono'
    · apply Measurable.aestronglyMeasurable
      unfold f wave;fun_prop
    exact .of_forall (fun x => (Real.norm_eq_abs _).le.trans (wave_bound _ _))
  have hs : Integrable (fun x => f x^2) μ := by
    apply (integrable_const (1:ℝ)).mono'
    · apply Measurable.aestronglyMeasurable
      unfold f wave;fun_prop
    exact .of_forall (fun x => (Real.norm_eq_abs _).le.trans (sq_bound _ _ _))
  have h1 : Integrable (fun v : ℝ × ℝ => f v.1 ^ 2) (μ.prod μ) := by
    simpa using hs.mul_prod (integrable_const (μ := μ) (1:ℝ))
  have h2 : Integrable (fun v : ℝ × ℝ => f v.2 ^ 2) (μ.prod μ) := by
    simpa using (integrable_const (μ := μ) (1:ℝ)).mul_prod hs
  have h3 : Integrable (fun v : ℝ × ℝ => f v.1 * f v.2) (μ.prod μ) := hi.mul_prod hi
  have he : (fun v => pairDiff w v t) =
      (fun v : ℝ × ℝ => f v.1^2+f v.2^2-2*(f v.1*f v.2)) := by
    ext;unfold pairDiff f;ring
  erw [he,integral_sub (h1.add h2) (h3.const_mul _),integral_add h1 h2,
    integral_const_mul,integral_prod_mul,integral_prod _ h1,integral_prod _ h2]
  simp only [integral_const,probReal_univ,one_smul]
  change _ ≤ 2*(∫ x, f x^2 ∂μ)
  linarith only [sq_nonneg (∫ x, f x ∂μ)]

end Wits.Gaussian.Local.Sites
