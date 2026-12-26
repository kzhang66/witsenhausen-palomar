/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKSwitch
public import WitsBenchmark.TblMesh_T_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


def sourceShape (x : ℝ) := Real.exp (-(x^2/50))
def Harea (x : ℝ) := ∫ y in (0:ℝ)..x, sourceShape y
def termG (x : ℝ) (k : ℕ) :=
  x^(2*k+1) / ((2*(k:ℝ)+1)*50^k*(k.factorial:ℝ))
def areaPoly (x : ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, (-1:ℝ)^k*termG x k

theorem area_integrand (n : ℕ) (x : ℝ) :
    IntervalIntegrable (fun y : ℝ => Discrete.polynomial n (y^2/50)) volume 0 x := by
  exact Continuous.intervalIntegrable (by unfold Discrete.polynomial;fun_prop) _ _

theorem area_identity (n : ℕ) (x : ℝ) :
    (∫ y in (0:ℝ)..x, Discrete.polynomial n (y^2/50)) = areaPoly x n := by
  unfold Discrete.polynomial areaPoly
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have he (y : ℝ) : (-(y^2/50))^k/(k.factorial:ℝ) =
        ((-1:ℝ)^k/(50^k*(k.factorial:ℝ)))*y^(2*k) := by
      rw [←neg_one_mul (y^2/50),mul_pow,div_pow,pow_mul]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
    unfold termG
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · exact fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _

theorem area_sandwich {x : ℝ} (hx : 0 ≤ x) :
    areaPoly x 220 ≤ Harea x ∧ Harea x ≤ areaPoly x 221 := by
  have hi : IntervalIntegrable sourceShape volume 0 x :=
    Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _
  rw [←area_identity,←area_identity]
  exact ⟨intervalIntegral.integral_mono_on hx (area_integrand _ _) hi
    (fun _ _ => Discrete.odd_lower 220 (by decide) (by positivity)),
    intervalIntegral.integral_mono_on hx hi (area_integrand _ _)
    (fun _ _ => Discrete.even_upper 221 (by decide) (by positivity))⟩

theorem area_reflect (x : ℝ) : Harea (-x) = -Harea x := by
  have he := intervalIntegral.integral_comp_neg (a:=0) (b:=x) sourceShape
  rw [neg_zero] at he
  simp only [show ∀ y, sourceShape (-y) = sourceShape y by intro y;unfold sourceShape;rw [neg_sq]] at he
  unfold Harea
  rw [he,intervalIntegral.integral_symm (a:=(-x)) (b:=0)]

theorem area_mono : Monotone Harea := by
  have hi (a b : ℝ) : IntervalIntegrable sourceShape volume a b :=
    Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _
  intro x y hxy
  unfold Harea
  rw [←intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x y)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy
    (fun x _ => (Real.exp_pos _).le))

end Wits.Gaussian.V13.FixedPath
