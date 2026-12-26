/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferRow

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Fine

theorem packet_rate {b F M r k : ℝ} (h₁ : rad b ≤ r) (hk : 0 ≤ k)
    (h₂ : 0.16/F+1/M ≤ k^2) :
    packetError b F M ≤ 1.2e-7+r*k := by
  exact add_le_add le_rfl (mul_le_mul h₁ (Real.sqrt_le_iff.mpr ⟨hk,h₂⟩) (Real.sqrt_nonneg _)
    ((show 0 ≤ rad b by unfold rad;positivity).trans h₁))

theorem pass_radii :
    rad 0 ≤ 4.8203e-11 ∧ rad 2.1503250588 ≤ 3.833e-12 ∧ rad 2.1557988283 ≤ 2.807e-12 := by
  unfold rad
  refine ⟨?_,?_,?_⟩ <;>
    rw [add_comm,← le_sub_iff_add_le,Real.sqrt_le_iff] <;> norm_num

theorem packet_rates :
    packetError 0 1.05e-10 8.05e-11 ≤ 6e-6 ∧
    packetError 0 5.55e-16 3.378e-16 ≤ 0.002748 ∧
    packetError 2.1503250588 5.55e-16 3.378e-16 ≤ 0.000219 ∧
    packetError 2.1557988283 5.55e-16 3.378e-16 ≤ 0.000161 := by
  obtain ⟨h₀,h₁,h₂⟩ := pass_radii
  refine ⟨?_,?_,?_,?_⟩
  · exact (packet_rate (k:=118094) h₀ (by norm_num) (by norm_num)).trans (by norm_num)
  · exact (packet_rate (k:=56996666) h₀ (by norm_num) (by norm_num)).trans (by norm_num)
  · exact (packet_rate (k:=56996666) h₁ (by norm_num) (by norm_num)).trans (by norm_num)
  exact (packet_rate (k:=56996666) h₂ (by norm_num) (by norm_num)).trans (by norm_num)

theorem start_bounds :
    5.1e-8+rad 0/sqrt 1.05e-10 ≤ 4.76e-6 ∧
    5.1e-8+rad 0/sqrt 5.55e-16 ≤ 0.002047 := by
  have h₁ : 1.024e-5 ≤ sqrt 1.05e-10 := Real.le_sqrt_of_sq_le (by norm_num)
  have h₂ : 2.355e-8 ≤ sqrt 5.55e-16 := Real.le_sqrt_of_sq_le (by norm_num)
  constructor <;> rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)] <;>
    linarith only [h₁,h₂,pass_radii.1]

end Wits.Gaussian.V14.InlineTransfer
