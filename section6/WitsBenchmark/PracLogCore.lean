/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracEntropy_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

open Real (log)

theorem den_shift (hx : 0 < x) (hy : 0 < y) (g t s : ℝ) :
    tilt g t x y * exp ((s^2-g^2)*t^2/2) +
    (1-tilt g t x y) * exp ((s^2-g^2)*(1-t)^2/2) =
      den s t x y / den g t x y := by
  have h1 (z : ℝ) : exp (g^2*z^2/2) * exp ((s^2-g^2)*z^2/2) = exp (s^2*z^2/2) := by
    rw [← Real.exp_add];congr 1;ring
  rw [(tilt_pair hx hy g t).2.2,tilt,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_mul_eq_mul_div,div_mul_eq_mul_div,h1,h1,← add_div]
  rfl

theorem log_den (hx : 0 < x) (hy : 0 < y) (g t s : ℝ) :
    g*shape g t x y*(s-g) ≤ log (den s t x y)-log (den g t x y) := by
  obtain ⟨h1,h2,_⟩ := tilt_pair hx hy g t
  have hh := log_average h1 h2 (by ring) ((s^2-g^2)*t^2/2) ((s^2-g^2)*(1-t)^2/2)
  rw [den_shift hx hy,Real.log_div (den_pos hx hy s t).ne' (den_pos hx hy g t).ne'] at hh
  have hv := mul_nonneg (shape_limit hx hy g t).1 (sq_nonneg (s-g))
  unfold shape curvature at hv ⊢
  linarith only [hh,hv]

theorem core_pos (hx : 0 < x) (hy : 0 < y) (hg : 0 < g) (t : ℝ) :
    0 < core g t x y := by
  rw [core_formula hx hy]
  exact div_pos (mul_pos norm_pos (by positivity)) (den_pos hx hy _ _)

theorem log_core (hx : 0 < x) (hy : 0 < y) (hg : 0 < g) (t : ℝ) :
    log (core g t x y) = log unitFactor+3*log g-log (den g t x y) := by
  rw [core_formula hx hy,Real.log_div (mul_pos norm_pos (pow_pos hg _)).ne'
    (den_pos hx hy g t).ne',Real.log_mul norm_pos.ne' (pow_pos hg _).ne',Real.log_pow]
  norm_num

def slope (g t x y : ℝ) := 3/g-g*shape g t x y

theorem support_log (hx : 0 < x) (hy : 0 < y) (hg : 0 < g) (hs : 0 < s) (t : ℝ) :
    log (core s t x y) ≤ log (core g t x y)+slope g t x y*(s-g) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hs hg)
  rw [Real.log_div hs.ne' hg.ne'] at h1
  have h2 : 3/g*(s-g) = 3*(s/g-1) := by field_simp
  rw [log_core hx hy hs,log_core hx hy hg,slope,sub_mul,h2]
  linarith only [h1,log_den hx hy g t s]

end Wits.Gaussian.Local.Charge
