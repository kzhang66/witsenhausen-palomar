/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowLift

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

def fieldNorm (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ) (u : Rows n) :=
  Real.sqrt (pairing C f t u u)

theorem nonnegative_pair (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (u : Rows n) :
    0 ≤ pairing C f t u u := by
  refine Finset.sum_nonneg fun i _ =>
    intervalIntegral.integral_nonneg (hs i).le (fun x _ =>
      mul_nonneg (mul_self_nonneg _) (hp x).le)

theorem norm_sq (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (u : Rows n) :
    fieldNorm C f t u ^ 2 = pairing C f t u u := Real.sq_sqrt (nonnegative_pair hp hs u)

theorem field_cs (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) {u v : Rows n}
    (hu : ∀ i, Continuous (u i)) (hv : ∀ i, Continuous (v i)) :
    |pairing C f t u v| ≤ fieldNorm C f t u * fieldNorm C f t v := by
  have hb (a : ℝ) : 0 ≤ pairing C f t u u * (a*a) + 2*pairing C f t u v * a +
      pairing C f t v v := by
    refine le_trans (nonnegative_pair hp hs (fun i x => a*u i x+v i x)) (le_of_eq ?_)
    simp only [pairing,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := hu i
    have hj := hv i
    simp only [←intervalIntegral.integral_mul_const,←intervalIntegral.integral_const_mul]
    rw [←intervalIntegral.integral_add,←intervalIntegral.integral_add]
    · apply intervalIntegral.integral_congr
      intro x _
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have he := discrim_le_zero hb
  unfold discrim at he
  have hn (w : Rows n) : 0 ≤ fieldNorm C f t w := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (hn u) (hn v))
  rw [sq_abs,mul_pow,norm_sq hp hs,norm_sq hp hs]
  linarith

end Wits.Gaussian.V13.Flow
