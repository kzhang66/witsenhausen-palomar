/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeAreaLaw_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Source
open Parameters Reference Central Outer Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000
variable {x a b c u v r : ℝ} {n : ℕ} {p q : Scores} {j : Bin}

def lowerCell (j : Bin) (p q : Scores) (n : ℕ) :=
  integralBound (center n) (nodePrice j p q n (left n)) (nodePrice j p q n (left (n+1)))

theorem one_bin (j : Bin) (p q : Scores) (hn : n < 6000)
    (hi : IntervalIntegrable (weighted j p q) volume (left n) (left (n+1))) :
    lowerCell j p q n ≤ ∫ x in left n..left (n+1), weighted j p q x := by
  have hn' : (n:ℝ) < 6000 := by exact_mod_cast hn
  have hc : center n ∈ Icc (49:ℝ) 56 := by
    simp only [center,left,mem_Icc]
    constructor <;> linarith only [hn',Nat.cast_nonneg (α:=ℝ) n]
  have he : left n ≤ left (n+1) := by rw [step];linarith
  let u := nodePrice j p q n (left n)
  let v := nodePrice j p q n (left (n+1))
  have hd : 0 ≤ dens classical (center n) := gaussianPDFReal_nonneg ..
  have hb : 0 ≤ ∫ x in left n..left (n+1), weighted j p q x :=
    intervalIntegral.integral_nonneg he (fun x _ =>
      mul_nonneg (gaussianPDFReal_nonneg ..) (payment_nonneg j p q x))
  change 0.001 * dens classical (center n) * max 0 (price (center n) u v) ≤ _
  rw [mul_max_of_nonneg _ _ (mul_nonneg (by norm_num) hd),mul_zero]
  refine max_le hb ?_
  rw [mul_comm (0.001:ℝ),mul_assoc,← prim_price,←intervalIntegral.integral_const_mul,
    show center n-0.0005 = left n by unfold center;ring,
    show center n+0.0005 = left (n+1) by rw [step];unfold center;ring]
  have ht : Continuous (fun x => dens classical (center n) *
      (slope (center n) x * line u v (center n) x)) := by unfold slope line;fun_prop
  rw [intervalIntegral.integral_of_le he,intervalIntegral.integral_of_le he,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_mono_on
    (((intervalIntegrable_iff_integrableOn_Icc_of_le he).mp
      (ht.intervalIntegrable ..)).mono_set Ioo_subset_Icc_self)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le he).mp hi).mono_set Ioo_subset_Icc_self)
    measurableSet_Ioo
  intro x hx
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_left (below j p q hn hx)
    (mul_nonneg hd (slope_positive hc (near_center hx)))).trans
      (mul_le_mul_of_nonneg_right (density_line (near_center hx)) (payment_nonneg j p q x))
end Wits.Gaussian.V14.RayProof.Midpoint.Source
