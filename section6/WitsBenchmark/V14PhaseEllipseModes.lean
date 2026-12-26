/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKCheb
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

namespace Ellipse

open Complex (I)
def mode (k : ℤ) (t : ℝ) : ℂ := Complex.exp ((k:ℂ)*I*t)
def circle6 (t : ℝ) := 6 * mode 1 t

theorem mode_cont (k : ℤ) : Continuous (mode k) := by unfold mode;fun_prop

theorem mode_add (k l : ℤ) (t : ℝ) : mode k t * mode l t = mode (k+l) t := by
  rw [mode,mode,mode,←Complex.exp_add,Int.cast_add,add_mul,add_mul]

theorem mode_norm (k : ℤ) (t : ℝ) : ‖mode k t‖ = 1 := by
  rw [mode,show (k:ℂ)*I*t = ((k*t:ℝ):ℂ)*I by push_cast;ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem circle_norm (t : ℝ) : ‖circle6 t‖ = 6 := by
  rw [circle6,norm_mul,mode_norm]
  norm_num

theorem circle_pos (t : ℝ) : circle6 t ≠ 0 :=
  norm_pos_iff.mp (by rw [circle_norm];norm_num)

theorem circle_pow (n : ℕ) (t : ℝ) :
    circle6 t ^ n = (6:ℂ)^n * mode n t ∧
    (circle6 t)⁻¹ ^ n = ((6:ℂ)^n)⁻¹ * mode (-n) t := by
  have he : (mode 1 t)^n = mode n t := by
    rw [mode,mode,←Complex.exp_nat_mul,Int.cast_one,Int.cast_natCast]
    ring_nf
  have hn : (mode n t)⁻¹ = mode (-n) t := by
    rw [mode,mode,←Complex.exp_neg,Int.cast_neg,neg_mul,neg_mul]
  rw [inv_pow,circle6,mul_pow,he,mul_inv,hn]
  exact ⟨rfl,rfl⟩

theorem mode_integral (k : ℤ) :
    (∫ t in (0:ℝ)..2*Real.pi, mode k t) =
      if k = 0 then ((2*Real.pi:ℝ):ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [mode]
  have hc : (k:ℂ)*I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
  rw [if_neg hk]
  unfold mode
  rw [integral_exp_mul_complex hc,show (k:ℂ)*I*((2*Real.pi:ℝ):ℂ) =
      (k:ℂ)*(2*Real.pi*I) by push_cast;ring,Complex.exp_int_mul_two_pi_mul_I]
  simp

end Ellipse

end Wits.Gaussian.V14.Phase
