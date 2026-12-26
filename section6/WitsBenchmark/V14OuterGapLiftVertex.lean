/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftBell_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {l u z y K A : ℤ} {a : Entry} {d x m F k α β : ℝ}

theorem unrestricted (hk : 0 < k) (he : α^2 ≤ 2*k*F) :
    α*m-k*m^2/2 ≤ F := by
  apply le_of_mul_le_mul_left _ hk
  linarith only [he,sq_nonneg (k*m-α)]

theorem clipped {H : ℝ} (hm : m ≤ H) (hk : 0 < k) (hh : k*H ≤ α)
    (he : H*(2*α-k*H) ≤ 2*F) :
    α*m-k*m^2/2 ≤ F := by
  linarith only [he,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hm),
    mul_nonneg hk.le (sq_nonneg (H-m))]

theorem vertex_ok (hd : d ∈ Icc (q l) (q u)) (hx : x ∈ Icc (q z) (q y))
    (hm : Envelope (d+x) m) (hk : 0 < k) (hK : k = (K:ℝ)/10^18)
    (hw : vertex l u z y K A a = true) (hn : 0 ≤ m) :
    amount A*m-k*m^2/2 ≤ amount a.f := by
  simp only [vertex,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hw
  subst k
  rcases hw with hw | ⟨⟨hb,hc⟩,he⟩
  · have hh := Int.cast_le (R:=ℝ) |>.mpr hw
    have ht : amount A ≤ amount (max A 0) := by
      unfold amount
      exact div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left _ _)) (by norm_num)
    refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_right ht hn) le_rfl) (unrestricted hk ?_)
    unfold amount
    push_cast at hh ⊢
    linarith only [hh]
  · have hh := Int.cast_le (R:=ℝ) |>.mpr hc
    have hi := Int.cast_le (R:=ℝ) |>.mpr he
    apply clipped (band_ok hd hx hm hb) hk <;> unfold amount <;> push_cast at hh hi <;>
      linarith only [hh,hi]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
