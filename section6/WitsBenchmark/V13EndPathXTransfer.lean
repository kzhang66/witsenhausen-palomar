/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXEnergy

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}


theorem sq_near {s r : ℝ} (h : |s-r| ≤ 1.4/10^19) :
    s^2 ≤ 1.04*r^2+26*(1.4/10^19)^2 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at he
  nlinarith only [he,sq_nonneg (r-25*(s-r))]

theorem transfer_square {p q : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hpq : p ≤ q) (hwidth : q-p ≤ 2.01)
    (h : ∀ x ∈ Icc p q, |f x-g x| ≤ 1.4/10^19) :
    squareW f p q ≤ 1.04*squareW g p q+2.01*(26*(1.4/10^19)^2) := by
  have hi : Continuous (fun x => 1.04*g x^2) := by fun_prop
  have he := intervalIntegral.integral_mono_on (μ:=volume)
    (g:=fun x => 1.04*g x^2+26*(1.4/10^19)^2) hpq
    ((hf.pow 2).intervalIntegrable _ _) ((hi.add continuous_const).intervalIntegrable _ _)
    (fun x hx => sq_near (h x hx))
  rw [intervalIntegral.integral_add (hi.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at he
  exact he.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hwidth (by positivity)))

theorem near_poly_energy {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x, |x| ≤ 1.00061 → |f x-poly46 a x| ≤ 1.4/10^19) :
    wideW f ≤ 6.03*innerW f+8/10^36 := by
  have he : wideW f ≤ 1.04*wideW (poly46 a)+2.01*(26*(1.4/10^19)^2) :=
    transfer_square hf (poly46_cont a) (by norm_num) (by norm_num)
      (fun x hx => h x (abs_le.mpr hx))
  have hi : innerW (poly46 a) ≤ 1.04*innerW f+2.01*(26*(1.4/10^19)^2) :=
    transfer_square (poly46_cont a) hf (by norm_num) (by norm_num)
      (fun x hx => by rw [abs_sub_comm];exact h x ((abs_le.mpr hx).trans (by norm_num)))
  have hp : 0 ≤ innerW f := by rw [inner_scalar];exact scalar_nonneg _
  linarith only [he,hi,hp,basis_energy a]

end Wits.Gaussian.V13.FixedPath
