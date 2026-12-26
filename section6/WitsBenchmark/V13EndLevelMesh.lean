/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndLevelFourier

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Discrete
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
open Complex (I)
open scoped Interval
variable {F : ℂ → ℂ} {A B D c w : ℝ}

def mesh (M : ℝ) (f : ℝ → ℝ) := M⁻¹ * ∑' n : ℤ, f (n/M)

theorem translate_grid (h : Band F A B D) {f : ℝ → ℝ}
    (he : ∀ x : ℝ, F x = (f x:ℂ)) (hm : 0 < 10*A) :
    Summable (fun n : ℤ => f (n/(10*A))) ∧
    periodicSum F (10*A) 0 = (mesh (10*A) f : ℂ) := by
  have hs := grid_series h hm 0
  simp only [scale,zero_add,he] at hs
  have hc : ((10*A:ℝ):ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hh := hs.mul_left ((10*A:ℝ):ℂ)
  simp only [mul_inv_cancel_left₀ hc] at hh
  refine ⟨?_,?_⟩
  · apply Summable.of_norm
    simpa only [Complex.norm_real] using hh.norm
  · simp only [periodicSum,scale,zero_add,he,mesh,Complex.ofReal_mul,Complex.ofReal_inv,
      Complex.ofReal_tsum,tsum_mul_left]

theorem mesh_bound (h : Band F A B D) {f : ℝ → ℝ} (he : ∀ x : ℝ, F x = (f x:ℂ)) :
    |mesh (10*A) f - ∫ x, f x| ≤ 2*B/(Real.exp (20*Real.pi)-1) := by
  have hm : 0 < 10*A := by linarith [h.large]
  have hh := grid_error h
  rw [(translate_grid h he hm).2] at hh
  simp_rw [he] at hh
  rw [integral_complex_ofReal,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  exact hh

end Wits.Gaussian.V13.Discrete
