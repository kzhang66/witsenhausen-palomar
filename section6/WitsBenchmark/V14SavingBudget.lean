/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingSumHats
public import WitsBenchmark.V14SavingLinear

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

theorem budget_sum {x k d u v w r : ℕ} (hp : p.σ=5) (hx : 160 ≤ x) (hx' : x ≤ 295)
    (h : WellFormed x u v) (hc : ConvexRow d k w) (hr : paidUp x k r u v w) :
    Aupper p (location x) (((k:ℝ)+1)/100) (smooth w) ≤ asDyadic r := by
  have hit := probed (i:=x+320) (by omega) (by omega)
  have hz := add_le_add (hats_pay hp hx hx' h hc) (last_bound (k:=k) hp hx' hit)
  have hm : (finalSum u v w + (residue x k:ℝ))*scale ≤ r*(1000000000:ℝ)*qLow x := by
    unfold paidUp at hr
    exact_mod_cast hr
  rw [Aupper,read_scale,div_le_iff₀ (Geo.tpos _ _)]
  apply le_trans hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (tail_true hp (by omega) (probed hx (by omega))).1 (by unfold scale;positivity))
  rw [← add_div,readQ,readQ,readQ,← add_div,div_div,div_mul_div_comm]
  have hq := qpos
  have h₀ : 0 < (scale:ℝ) := by norm_num [scale]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hm hq.le]

theorem far_price {d k w i : ℕ} (hc : ConvexRow d k w) (hi : i ≤ 320) :
    far (((k:ℝ)+1)/100) ((d:ℝ)/40) (knot i) ≤ smooth w i := by
  have he := (cvx hc hi).2.1
  unfold ceiling at he
  have hh : (10000000:ℝ)*((k:ℝ)+1)+25000*(((d-2*i:ℕ):ℝ)^2+((2*i-d:ℕ):ℝ)^2)
      ≤ uz w i+25000*((d+320-2*i:ℕ):ℝ)^2 := by exact_mod_cast he
  rw [trunc,trunc,trunc] at hh
  push_cast at hh
  have h₁ : max ((d:ℝ)/40+8-(i:ℝ)/20) 0 = max ((d:ℝ)+320-2*i) 0 /40 := by
    rw [← max_div_div_right (by norm_num : (0:ℝ)≤40),zero_div]
    exact congrArg (fun z => max z 0) (by ring)
  unfold far smooth knot
  rw [h₁]
  by_cases h₀ : 2*(i:ℝ) ≤ d
  · rw [max_eq_left (by linarith only [h₀] : 0 ≤ (d:ℝ)-2*i),
      max_eq_right (by linarith only [h₀] : 2*(i:ℝ)-d ≤ 0)] at hh
    linarith only [hh]
  rw [max_eq_right (by linarith only [h₀] : (d:ℝ)-2*i ≤ 0),
    max_eq_left (by linarith only [h₀] : 0 ≤ 2*(i:ℝ)-d)] at hh
  linarith only [hh]

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
