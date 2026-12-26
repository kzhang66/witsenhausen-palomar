/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracOverlap
public import Wits.BoxMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {P₀ : ℝ → ℝ} {M N t₀ D β : ℝ}

theorem sum_harm (ha : 0 < a) (hb : 0 ≤ b) : 0 ≤ harm a b ∧ harm a b ≤ b := by
  unfold harm
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith [sq_nonneg b])⟩

theorem lower_harm (ha : 0 < a) (hb : 0 ≤ b) (hx : a ≤ x) : harm a b ≤ harm x b := by
  unfold harm
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg b)]

theorem integrated (hp : Continuous P₀) (hh : ∀ y, 0 < P₀ y) (u : ℝ) (hn : 0 ≤ N) :
    Integrable (fun y => harm (P₀ y) (N*φ u y)) := by
  have ht : Continuous (φ u) := by unfold φ gaussianPDFReal; fun_prop
  apply ((integrable_gaussianPDFReal u 1).const_mul N).mono'
  · unfold harm
    exact ((hp.mul (continuous_const.mul ht)).div (hp.add (continuous_const.mul ht))
      (fun y => (add_pos_of_pos_of_nonneg (hh y) (mul_nonneg hn (phi_pos u y).le)).ne')).aestronglyMeasurable
  filter_upwards with y
  have he := sum_harm (hh y) (mul_nonneg hn (phi_pos u y).le)
  rw [Real.norm_eq_abs,abs_of_nonneg he.1]
  exact he.2

theorem shifted_φ (a x z : ℝ) : φ x (z+a) = φ (x-a) z := by
  unfold φ
  rw [normalize,normalize]
  unfold W
  ring_nf

theorem shifted_overlap (hM : 0 < M) (a u N : ℝ) :
    (∫ y, harm (M*φ a y) (M*N*φ u y)) = M * overlap (u-a) N := by
  rw [overlap,← integral_const_mul]
  apply Eq.trans (integral_add_right_eq_self (fun y => harm (M*φ a y) (M*N*φ u y)) a).symm
  apply integral_congr_ae
  filter_upwards with y
  rw [shifted_φ,shifted_φ,sub_self,mul_assoc M N,harm,harm,← mul_add]
  rw [mul_mul_mul_comm M _ M _,mul_assoc M M,mul_div_mul_left _ _ hM.ne',mul_div_assoc]

theorem below_one (u a : ℝ) : (∫ y in Iio (a+1), φ u y) = TableBound.Q (u-a-1) := by
  rw [TableBound.Q,← integral_indicator_one measurableSet_Ici,noise,
    integral_gaussianReal_eq_integral_smul one_ne_zero,← integral_indicator measurableSet_Iio]
  have hh : (∫ z, gaussianPDFReal 0 1 z • (Ici (u-a-1)).indicator (1 : ℝ → ℝ) z) =
      ∫ z in Ici (u-a-1), φ 0 z := by
    rw [← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards with z
    by_cases ht : z ∈ Ici (u-a-1) <;> simp [ht,φ]
  rw [hh,integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ioi]
  apply Eq.trans (integral_sub_left_eq_self ((Iio (a+1)).indicator (φ u)) volume u).symm
  apply integral_congr_ae
  filter_upwards with z
  have he : u-z ∈ Iio (a+1) ↔ z ∈ Ioi (u-a-1) := by simp only [mem_Iio,mem_Ioi]; constructor <;> intro <;> linarith
  by_cases hz : z ∈ Ioi (u-a-1)
  · rw [indicator_of_mem (he.mpr hz),indicator_of_mem hz]
    unfold φ
    rw [normalize,normalize]
    unfold W
    ring_nf
  simp [hz,mt he.mp hz]

end Wits.Gaussian.V14.Geo
