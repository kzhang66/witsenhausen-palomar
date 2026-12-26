/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgePairReceipt
public import WitsBenchmark.V14OuterLimits

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Source
open Parameters Reference Central Outer Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000
variable {x a b c u v r : ℝ} {n : ℕ} {p q : Scores} {j : Bin}

/-- A global lower affine bound on each Gaussian source bin. -/
def base : ℝ := 0.999999995
def slope (c x : ℝ) := base - c/25*(x-c)
def line (u v c x : ℝ) := (u+v)/2 + 1000*(v-u)*(x-c)
def price (c u v : ℝ) := base*((u+v)/2) - c/300000*(v-u)
def integralBound (c u v : ℝ) :=
  0.001 * dens classical c * max 0 (price c u v)

theorem density_line (hx : |x-c| ≤ 0.0005) :
    dens classical c * slope c x ≤ dens classical x := by
  have h := dens_change (p:=classical) rfl c (x-c)
  rw [add_sub_cancel] at h
  rw [h,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (gaussianPDFReal_nonneg ..)
  refine le_trans ?_ (Real.add_one_le_exp _)
  have hq := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hq
  unfold slope base
  linarith only [hq]

theorem slope_positive (hc : c ∈ Icc (49:ℝ) 56) (hx : |x-c| ≤ 0.0005) : 0 ≤ slope c x := by
  have he := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hx)
    (by linarith only [hc.1] : 0 ≤ c)
  unfold slope base
  linarith only [he,hc.2]

def primitive (c u v x : ℝ) :=
    base*((u+v)/2)*(x-c) +
    (base*1000*(v-u) - c/25*((u+v)/2))/2*(x-c)^2 -
    c/25*1000*(v-u)/3*(x-c)^3

theorem prim_slope (c u v x : ℝ) : HasDerivAt (primitive c u v)
    (slope c x * line u v c x) x := by
  have h := (hasDerivAt_id' x).sub_const c
  refine HasDerivAt.congr_deriv (((h.const_mul (base*((u+v)/2))).add ((h.pow 2).const_mul
    ((base*1000*(v-u) - c/25*((u+v)/2))/2))).sub
      ((h.pow 3).const_mul (c/25*1000*(v-u)/3))) (Eq.symm ?_)
  unfold slope line
  ring

theorem prim_price (c u v : ℝ) :
    (∫ x in (c-0.0005)..(c+0.0005), slope c x * line u v c x) =
      0.001 * price c u v := by
  have h : Continuous (fun x => slope c x * line u v c x) := by unfold slope line;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => prim_slope c u v x)
    (h.intervalIntegrable ..)]
  unfold primitive price
  ring
end Wits.Gaussian.V14.RayProof.Midpoint.Source
