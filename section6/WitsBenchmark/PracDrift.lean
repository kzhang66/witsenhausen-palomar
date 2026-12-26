/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracParts
public import WitsBenchmark.PracSidesBound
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

open Low

def C (z : ℝ) := (z^2-1)/2
def core (f : ℝ → ℝ) (z : ℝ) := 2*f z-z/2*(f z)^2-f z*deriv f z
def coreRate (f : ℝ → ℝ) (z : ℝ) :=
  2*deriv f z-((f z)^2/2+z*f z*deriv f z)-
    ((deriv f z)^2+f z*deriv (deriv f) z)
def tail (h f : ℝ → ℝ) (z : ℝ) := C z*(h z-f z)
def tailRate (h f : ℝ → ℝ) (z : ℝ) :=
  z*(h z-f z)+C z*(deriv h z-deriv f z)

theorem C_deriv (z : ℝ) : HasDerivAt C z z := by
  convert (((hasDerivAt_id' z).pow 2).sub_const 1).div_const 2 using 1
  · rfl
  ring

theorem C_nice : Nice C := (nice_id.sq.sub (nice_const _)).half

theorem core_deriv (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f)) (z : ℝ) :
    HasDerivAt (core f) (coreRate f z) z := by
  have hd := (hf z).hasDerivAt
  convert ((hd.const_mul 2).sub (((hasDerivAt_id' z).div_const 2).mul
    (hd.pow 2))).sub (hd.mul (hf' z).hasDerivAt) using 1
  · rfl
  unfold coreRate
  simp only [Pi.pow_apply]
  ring

theorem tail_deriv (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) (z : ℝ) :
    HasDerivAt (tail h f) (tailRate h f z) z := by
  convert (C_deriv z).mul ((hh z).hasDerivAt.sub (hf z).hasDerivAt) using 1
  · rfl
  · rfl

theorem Band.core_zero (hs : Band ν w b) :
    Avg (fluxD (core (post ν)) (coreRate (post ν))) 0 := by
  have h1 : Nice (post ν) := (nice_const (2*w)).le (post_cont ν).measurable hs.abs_mean
  have h2 : Nice (deriv (post ν)) := by
    apply (nice_const (w^2)).le (measurable_deriv _)
    intro x
    rw [abs_of_nonneg (hs.var_bounds _).1]
    exact (hs.var_bounds _).2.2
  have h3 : Nice (deriv (deriv (post ν))) := by
    apply ((nice_const (2*w)).mul h2).le (measurable_deriv _)
    exact hs.third_bounds
  have hh : Nice (core (post ν)) :=
    (((nice_const 2).mul h1).sub (nice_id.half.mul h1.sq)).sub (h1.mul h2)
  have hr : Nice (coreRate (post ν)) :=
    (((nice_const 2).mul h2).sub (h1.sq.half.add ((nice_id.mul h1).mul h2))).sub
      (h2.sq.add (h1.mul h3))
  exact avg_flux hh hr (core_deriv (fun z => (posterior_variance ν z).differentiableAt)
    (fun z => (hs.post_second z).differentiableAt))

theorem Band.core_lower (hs : Band ν w b) (z : ℝ) :
    1-2*w^2+fluxD (core (post ν)) (coreRate (post ν)) z ≤ bend z (post ν z) := by
  unfold fluxD core coreRate bend
  linarith only [hs.inner z]

variable {p q : Side}
theorem Population.tail_zero (h : Population μ ν σ τ a m n w b p q) :
    Avg (edgeD (tail (post μ) (post ν)) (tailRate (post μ) (post ν))) 0 := by
  have h1 : Nice (post ν) := (nice_const (2*w)).le (post_cont ν).measurable h.inside.abs_mean
  have h2 : Nice (deriv (post ν)) := by
    apply (nice_const (w^2)).le (measurable_deriv _)
    intro x
    rw [abs_of_nonneg (h.inside.var_bounds _).1]
    exact (h.inside.var_bounds _).2.2
  have h3 : Nice (post μ) := (((nice_const 2).mul nice_id.abs).add (nice_const 4)).le
    (post_cont μ).measurable (fun z => (h.growth z).1)
  have h4 : Nice (deriv (post μ)) := by
    apply (nice_id.abs.add (nice_const 4)).sq.le (measurable_deriv _)
    intro x
    rw [abs_of_nonneg (h.growth _).2.1]
    exact (h.growth _).2.2
  exact avg_edge (C_nice.mul (h3.sub h1))
    ((nice_id.mul (h3.sub h1)).add (C_nice.mul (h4.sub h2)))
    (tail_deriv (fun z => (posterior_variance ν z).differentiableAt)
      (fun z => (posterior_variance μ z).differentiableAt))
    (by norm_num [tail,C]) (by norm_num [tail,C])

end Wits.Gaussian.Local.Scatter
