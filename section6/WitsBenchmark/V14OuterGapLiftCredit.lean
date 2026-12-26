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

variable {l u z y : ℤ} {a : Entry} {d x m : ℝ}

theorem credit_ok (hd : d ∈ Icc (q l) (q u)) (hx : x ∈ Icc (q z) (q y))
    (hm : Envelope (d+x) m) (hh : credit l u z y a = true) :
    amount a.price ≤ gaussianPDFReal 0 1 x*(d-m)^2 := by
  simp only [credit,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases hh with hh|⟨hh,hc⟩
  · rw [amount,hh,Int.cast_zero,zero_div]
    exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
  have he := band_ok hd hx hm hh
  have hv : amount (max (l*10^6-a.h) 0) ≤ |d-m| := by
    unfold amount
    rw [div_le_iff₀ (by norm_num)]
    push_cast
    apply max_le
    · unfold q at hd
      unfold amount at he
      linarith only [hd.1,he,le_abs_self (d-m)]
    · positivity
  have hp := pow_le_pow_left₀ (by unfold amount;positivity) hv 2
  rw [sq_abs] at hp
  apply le_trans _ (mul_le_mul (density_low hx) hp (sq_nonneg _) (gaussianPDFReal_nonneg ..))
  have hc' := Int.cast_le (R:=ℝ) |>.mpr hc
  push_cast at hc'
  unfold amount ex
  push_cast
  linarith only [hc']

end Lift
end Gap

end Wits.Gaussian.V14.Outer
