/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRulePhysicalMesh
public import WitsBenchmark.PracRuleCloudOpt

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}
variable {w v : ι → ℝ}

def trap (g : ℝ → ℝ) := (∑' j : ℤ, g (j/1040))/1040

theorem trap_integral {F : ℂ → ℂ} (he : ∀ t, realAxis F t = f (t/1040)/1040) :
    (∫ y, realAxis F y) = ∫ x, f x := by
  have he' (t : ℝ) : realAxis F t = f ((1/1040)*t)/1040 := by
    rw [he,show (1/1040)*t=t/1040 by ring]
  simp_rw [he']
  rw [integral_div,Measure.integral_comp_mul_left,smul_eq_mul]
  norm_num [abs_div]

theorem trap_sum {F : ℂ → ℂ} (he : ∀ t, realAxis F t = f (t/1040)/1040) :
    meshSum F = trap f := by
  unfold meshSum trap
  simp_rw [he,tsum_div_const]

theorem trap_summable {F : ℂ → ℂ} {A : ℤ → ℝ} (h : StripCap F A)
    (he : ∀ t, realAxis F t = f (t/1040)/1040) :
    Summable fun j : ℤ => f (j/1040) := by
  have hh := (mesh_summable h).mul_right (1040:ℝ)
  simpa only [he,div_mul_cancel₀ _ (by norm_num : (1040:ℝ) ≠ 0)] using hh

theorem price_sums (h : Cloud m u) :
    (Summable fun j : ℤ => pointDensity m u (j/1040)) ∧
    (Summable fun j : ℤ => pointPrice m u (j/1040)) :=
  ⟨trap_summable (density_strip h) (real_mass m u),trap_summable (price_strip h) (real_price m u)⟩

theorem trap_cost (h : Cloud m u) :
    |trap (pointDensity m u) - ∑ i, m i| < 1/10^40 ∧
    |trap (pointPrice m u) - fittedNoise m u| < 1/10^37 := by
  have hh := cloud_mesh h
  rw [trap_sum (real_mass m u),trap_sum (real_price m u),trap_integral (real_mass m u),
    trap_integral (real_price m u),density_total] at hh
  exact hh

end Wits.Gaussian.Reference.Rule
