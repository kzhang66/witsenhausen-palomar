/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXReflect
public import WitsBenchmark.V13EndPathZConstants

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}


def squareW (f : ℝ → ℝ) (p q : ℝ) := ∫ y in p..q, f y ^ 2
def wideW (f : ℝ → ℝ) := squareW f (-1.00061) 1.00061
def innerW (f : ℝ → ℝ) := squareW f (-1) 1

theorem inner_scalar (f : ℝ → ℝ) : innerW f = scalarW f f := by
  simp only [innerW,squareW,scalarW,pow_two]

theorem edge_area {p q : ℝ} (hpq : p ≤ q)
    (hb : ∀ x ∈ Icc p q, poly46 a x ^ 2 ≤ maxK*innerW (poly46 a)) :
    squareW (poly46 a) p q ≤ (q-p)*(maxK*innerW (poly46 a)) := by
  have he := intervalIntegral.integral_mono_on (μ:=volume) hpq
    (((poly46_cont a).pow 2).intervalIntegrable _ _) intervalIntegrable_const hb
  rw [intervalIntegral.integral_const,smul_eq_mul] at he
  exact he

theorem extended_energy (a : ℕ → ℝ) :
    wideW (poly46 a) ≤ (1+0.00061*46^2*Real.exp (45*46*0.00061))*innerW (poly46 a) := by
  have hl := edge_area (a:=a) (by norm_num : (-1.00061:ℝ) ≤ -1) (by
    intro x hx
    rw [inner_scalar]
    apply poly_left
    rw [abs_le];constructor <;> linarith [hx.1,hx.2])
  have hr := edge_area (a:=a) (by norm_num : (1:ℝ) ≤ 1.00061) (by
    intro x hx
    rw [inner_scalar]
    apply poly_right
    rw [abs_le];constructor <;> linarith [hx.1,hx.2])
  have hi (p q : ℝ) := ((poly46_cont a).fun_pow 2).intervalIntegrable (μ:=volume) p q
  have he : wideW (poly46 a) = squareW (poly46 a) (-1.00061) (-1) +
      innerW (poly46 a) + squareW (poly46 a) 1 1.00061 := by
    unfold wideW innerW squareW
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  rw [he]
  unfold maxK at hl hr
  linarith only [hl,hr]

theorem basis_energy (a : ℕ → ℝ) :
    wideW (poly46 a) ≤ 2.36^2*innerW (poly46 a) := by
  have he := (Real.sqrt_lt' (by norm_num : (0:ℝ)<2.36)).mp basis_factor
  refine (extended_energy a).trans (mul_le_mul_of_nonneg_right he.le ?_)
  rw [inner_scalar];exact scalar_nonneg _

end Wits.Gaussian.V13.FixedPath
