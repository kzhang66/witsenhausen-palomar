/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPick
public import WitsBenchmark.V14SavingLinear
public import WitsBenchmark.V14SavingAccRatio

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

variable {m l k j c start : ℕ} {F : ℕ → ℕ × ℕ}

theorem short_fee (hl : lowEnough l j c) (hc : c ≤ 2000) (hj : j ≤ 40)
    {i : ℕ} (hi : i < c) :
    WCell ((m:ℝ)/10) (((k:ℝ)+1)/100) (asDyadic l) ((j:ℝ)/40) i
      (readQ (rate m l j c F i)) := by
  left
  let b := min (ratioHi j i) (ratioHi j (c-1))
  have hh : b*scale < l*Q :=
    (Nat.mul_le_mul_right _ (min_le_right (ratioHi j i) _)).trans_lt hl
  have hb : ratio ((j:ℝ)/40) (node (i+1)) ≤ readQ b := by
    unfold b readQ
    rw [Nat.cast_min, ← min_div_div_right qpos.le]
    refine le_min (ratio_bound j i hj (by omega)) ?_
    apply le_trans _ (ratio_bound j (c-1) hj (by omega))
    apply ratio_mono (by positivity)
    unfold node
    exact add_le_add_right (div_le_div_of_nonneg_right (by exact_mod_cast
      (show i+1 ≤ c-1+1 by omega)) (by norm_num)) _
  have h := fee_quad l b j hh
  rw [rate,if_pos hi]
  exact ⟨hb.trans_lt h.1,(quadratic_mono (Real.exp_pos _) hb h.1 _).trans h.2⟩

theorem long_fee (hf : GoodPick m k start F) (hm : 0 < m) (hl : 0 < l)
    (hc : start ≤ c) (hj : j ≤ 40) {i : ℕ} (hi : i < 2000) (hi' : c ≤ i) :
    WCell ((m:ℝ)/10) (((k:ℝ)+1)/100) (asDyadic l) ((j:ℝ)/40) i
      (readQ (rate m l j c F i)) := by
  obtain ⟨hh,q,v,hv,hw,hs⟩ := hf i (hc.trans hi')
  have ht : zTrial v ≤ node i := by
    unfold zTrial node zGrid
    apply add_le_add_right
    exact div_le_div_of_nonneg_right (by exact_mod_cast hv ▸ hh) (by norm_num)
  right
  refine ⟨q,v,hs,ht,?_⟩
  have hr := ratio_bound j i hj hi
  have hb : 0 < ratioHi j i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,readQ,Nat.cast_zero,zero_div] at hr
    exact not_le.mpr (Real.exp_pos _) hr
  rw [rate,if_neg (not_lt.mpr hi'),← hw]
  unfold zTrial
  rw [← hv]
  exact (linear_mono (by unfold two68;positivity) (lift_high m (F i).2 i (F i).1 hh)
    (Real.exp_pos _) hr (by positivity) (by positivity) _).trans
      (fee_linear _ _ _ _ _ hm hl hb)

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
