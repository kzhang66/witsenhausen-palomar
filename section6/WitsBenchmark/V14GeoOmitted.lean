/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoTailBound
public import WitsBenchmark.V14GeoExpTail_M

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

def debit (l : ℝ) := bell l*(3600/l+240/l^2+8/l^3)

theorem below_tail (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hr : 5.5 ≤ r) (ha : |a| ≤ 11.4) (hv : v ∈ Icc (6.19:ℝ) 7.4) :
    (∫ y in Iio (1.5:ℝ), observation_loss p T r a v y) ≤ debit (v-1.5) := by
  let F := observation_loss p T r a v
  have he : (∫ y in Iio (1.5:ℝ), F y) = ∫ s in Ioi (0:ℝ), F (1.5-s) := by
    rw [← integral_indicator measurableSet_Iio,← integral_indicator measurableSet_Ioi,
      ← integral_sub_left_eq_self _ volume 1.5]
    apply integral_congr_ae
    filter_upwards with s
    simp [indicator]
  obtain ⟨hi,h1⟩ := exp_tail (by linarith [hv.1] : 0 < v-1.5)
  change (∫ y in Iio (1.5:ℝ), F y) ≤ _
  rw [he,debit,← h1,← integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun s => loss_nonnegative ht _ _ _ _)
    (hi.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  exact tail_point ht hk hp hr ha hv (abs_le.mpr ⟨by linarith,by linarith⟩)
    (by linarith [hv.1]) hs'.le (by rw [abs_of_nonpos (by linarith [hv.1])];ring)

theorem above_tail (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hr : 5.5 ≤ r) (ha : |a| ≤ 11.4) (hv : v ∈ Icc (6.19:ℝ) 7.4) :
    (∫ y in Ioi (14:ℝ), observation_loss p T r a v y) ≤ debit (14-v) := by
  let F := observation_loss p T r a v
  have he : (∫ y in Ioi (14:ℝ), F y) = ∫ s in Ioi (0:ℝ), F (14+s) := by
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self _ (14:ℝ)]
    apply integral_congr_ae
    filter_upwards with s
    simp [indicator]
  obtain ⟨hi,h1⟩ := exp_tail (by linarith [hv.2] : 0 < 14-v)
  change (∫ y in Ioi (14:ℝ), F y) ≤ _
  rw [he,debit,← h1,← integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun s => loss_nonnegative ht _ _ _ _)
    (hi.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  exact tail_point ht hk hp hr ha hv (abs_le.mpr ⟨by linarith,by linarith⟩)
    (by linarith [hv.2]) hs'.le (by rw [abs_of_nonneg (by linarith [hv.2])];ring)

end Wits.Gaussian.V14.Geo
