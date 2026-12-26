/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterAreaBounds
public import WitsBenchmark.V14OuterTail
public import WitsBenchmark.V14OuterPosterior

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

open Central Parameters
namespace Rows

def cellLaw (p : Parameters) (l r : ℝ) := p.source.restrict (Ioc l r)
instance (p : Parameters) (l r : ℝ) : IsFiniteMeasure (cellLaw p l r) := by
  unfold cellLaw;infer_instance

def massUnit (p : Parameters) := dens p 0 / (unitsH:ℝ)
theorem massUnit_pos (p : Parameters) : 0 < massUnit p :=
  div_pos (gaussianPDFReal_pos _ _ _ p.Vpos) units_positive

theorem cell_mass {p : Parameters} (hp : p.σ = 5) {l r : ℝ} (hr : l ≤ r) :
    (cellLaw p l r).real univ = massUnit p * (scaled r - scaled l) := by
  have he : (cellLaw p l r).real univ = ∫ x in Ioc l r, (1:ℝ) ∂p.source := by
    rw [setIntegral_const,smul_eq_mul,mul_one]
    simp [cellLaw,Measure.real]
  have ht (x : ℝ) : dens p x = dens p 0 * sourceShape x := by
    have h := dens_change hp 0 x
    simp only [zero_add,mul_zero,zero_mul,neg_div] at h
    exact h.trans (mul_comm _ _)
  have hi (a b : ℝ) : IntervalIntegrable sourceShape volume a b :=
    Continuous.intervalIntegrable (by unfold sourceShape;fun_prop) _ _
  have hu := units_positive
  rw [he,←integral_indicator measurableSet_Ioc,source,integral_gaussianReal_eq_integral_smul p.Vpos]
  calc
    _ = ∫ x in l..r, dens p 0 * sourceShape x := by
      rw [intervalIntegral.integral_of_le hr,←integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards with x
      simp only [smul_eq_mul,indicator,←ht]
      split <;> simp [dens]
    _ = _ := by
      unfold scaled Harea massUnit
      rw [intervalIntegral.integral_const_mul,←intervalIntegral.integral_add_adjacent_intervals
        (hi 0 l) (hi l r)]
      field_simp
      ring

theorem ratio {a b K x y : ℝ} (hK : 0 < K) (hx : 0 ≤ x) (hy : 0 < y)
    (hu : a ≤ K*x) (hl : K*y ≤ b) : a/b ≤ x/y := by
  have hb := (mul_pos hK hy).trans_le hl
  rw [div_le_div_iff₀ hb hy]
  linarith only [mul_le_mul_of_nonneg_right hu hy.le,mul_le_mul_of_nonneg_left hl hx]

end Rows

end Wits.Gaussian.V14.Outer
