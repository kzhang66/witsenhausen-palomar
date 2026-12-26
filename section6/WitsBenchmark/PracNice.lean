/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracAvg
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

def Nice (f : ℝ → ℝ) := Measurable f ∧ ∀ n : ℕ, Integrable (fun z => |f z|^n) noise

theorem Nice.int (hf : Nice f) : Integrable f noise := by
  apply (hf.2 1).mono' hf.1.aestronglyMeasurable
  exact .of_forall fun z => by simp

theorem nice_const (x : ℝ) : Nice (fun _ => x) :=
  ⟨measurable_const,fun _ => integrable_const _⟩

theorem nice_id : Nice (fun x => x) := by
  refine ⟨measurable_id,fun n => ?_⟩
  simpa only [← abs_pow] using (Transfer.noise_int n).abs

theorem Nice.abs (hf : Nice f) : Nice (fun z => |f z|) :=
  ⟨hf.1.abs,fun n => by simpa only [abs_abs] using hf.2 n⟩

theorem Nice.le (hf : Nice f) (hh : Measurable h) (hle : ∀ z, |h z| ≤ f z) : Nice h := by
  refine ⟨hh,fun n => (hf.2 n).mono' (hh.abs.pow_const _).aestronglyMeasurable ?_⟩
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |h z|^n)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((hle z).trans (le_abs_self _)) n

theorem Nice.add (hf : Nice f) (hh : Nice h) : Nice (fun z => f z+h z) := by
  refine ⟨hf.1.add hh.1,fun n => ?_⟩
  have hi := ((hf.2 n).add (hh.2 n)).const_mul ((2:ℝ)^n)
  apply hi.mono' (((hf.1.add hh.1).abs.pow_const _).aestronglyMeasurable)
  filter_upwards with z
  simp only [Real.norm_eq_abs,Pi.add_apply,abs_pow,abs_abs]
  have ht := abs_add_le (f z) (h z)
  rcases le_total |f z| |h z| with h1|h1
  · have h2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith : |f z+h z| ≤ 2*|h z|) n
    rw [mul_pow] at h2
    exact le_trans h2 (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith : |f z+h z| ≤ 2*|f z|) n
  rw [mul_pow] at h2
  exact le_trans h2 (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))

theorem Nice.mul (hf : Nice f) (hh : Nice h) : Nice (fun z => f z*h z) := by
  refine ⟨hf.1.fun_mul hh.1,fun n => ?_⟩
  apply ((hf.2 (n*2)).add (hh.2 (n*2))).mono'
    (((hf.1.fun_mul hh.1).abs.pow_const _).aestronglyMeasurable)
  filter_upwards with z
  simp only [Real.norm_eq_abs,Pi.add_apply,abs_pow,abs_abs,abs_mul,mul_pow,pow_mul]
  linarith only [sq_nonneg (|f z|^n-|h z|^n),sq_nonneg (|f z|^n),sq_nonneg (|h z|^n)]

theorem Nice.sub (hf : Nice f) (hh : Nice h) : Nice (fun z => f z-h z) := by
  simpa only [neg_one_mul,← sub_eq_add_neg] using hf.add ((nice_const (-1)).mul hh)

theorem Nice.sq (hf : Nice f) : Nice (fun z => f z^2) := by
  simpa only [pow_two] using hf.mul hf

theorem Nice.half (hf : Nice f) : Nice (fun z => f z/2) := by
  simpa only [div_eq_mul_inv] using hf.mul (nice_const (2⁻¹))

end Wits.Gaussian.Local.Scatter
