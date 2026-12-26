/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterRetained
public import WitsBenchmark.V14SavingOuterDecay

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

def debit (l : ℝ) := bell l*(14400/l+480/l^2+8/l^3)

theorem below_tail (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (hr : 5.5 ≤ r) (ha : |a| ≤ 41) (hv : v ∈ Icc (5:ℝ) 10) :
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
    (hr : 5.5 ≤ r) (ha : |a| ≤ 41) (hv : v ∈ Icc (5:ℝ) 10) :
    (∫ y in Ioi (18:ℝ), observation_loss p T r a v y) ≤ debit (18-v) := by
  let F := observation_loss p T r a v
  have he : (∫ y in Ioi (18:ℝ), F y) = ∫ s in Ioi (0:ℝ), F (18+s) := by
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self _ (18:ℝ)]
    apply integral_congr_ae
    filter_upwards with s
    simp [indicator]
  obtain ⟨hi,h1⟩ := exp_tail (by linarith [hv.2] : 0 < 18-v)
  change (∫ y in Ioi (18:ℝ), F y) ≤ _
  rw [he,debit,← h1,← integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun s => loss_nonnegative ht _ _ _ _)
    (hi.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  exact tail_point ht hk hp hr ha hv (abs_le.mpr ⟨by linarith,by linarith⟩)
    (by linarith [hv.2]) hs'.le (by rw [abs_of_nonneg (by linarith [hv.2])];ring)

end Wits.Gaussian.V14.Geo.OuterTrial
