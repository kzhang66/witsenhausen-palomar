/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHGroup
public import WitsBenchmark.V14SavingHShare
public import WitsBenchmark.V14SavingRowLower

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

variable {j k d w h e n m g : ℕ}

def creditValue (k j : ℕ) := ((credit k j:ℝ)-1)/10^9

theorem convert_bill (ht : rateOK j w e h n g) (he : paysShare k j w h g) :
    creditValue k j ≤ ((step j)^2*shortSum (step (j+1)) (payment w)-((k:ℝ)+1)/100)/payment w := by
  obtain ⟨hw,hs⟩ := short_price ht
  have hh : (10^7*((k:ℝ)+1)*10^18+((credit k j-1:ℕ):ℝ)*w)*2500000*Q ≤
      10^9*10^18*(j:ℝ)*j*h*g := by
    unfold paysShare at he
    exact_mod_cast he
  have hc : (credit k j:ℝ)-1 ≤ ((credit k j-1:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show credit k j ≤ credit k j-1+1 by omega)
  rw [le_div_iff₀ hw,le_sub_iff_add_le]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  have hc' := mul_le_mul_of_nonneg_right hc (show 0 ≤ (w:ℝ)*(Q:ℝ) by positivity)
  unfold creditValue step readQ payment
  have hq := qpos
  field_simp
  linarith only [hh,hc']

theorem full_credit (hk : k ≤ 24) (hr : inHand k j) :
    ∃ t > 0, creditValue k j ≤ ((step j)^2*shortSum (step (j+1)) t-((k:ℝ)+1)/100)/t := by
  rcases hr with h|⟨w,e,h,n,g,ht,he⟩
  · refine ⟨10^9,by norm_num,?_⟩
    rw [creditValue,h,Nat.cast_zero]
    have hh := (short_lower (show (0:ℝ)<10^9 by norm_num) (step (j+1))).1
    have hk' : (k:ℝ) ≤ 24 := by exact_mod_cast hk
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact sub_le_sub (mul_nonneg (sq_nonneg (step j)) hh) (by linarith only [hk'])
  exact ⟨payment w,(short_price ht).1,convert_bill ht he⟩

theorem credit_lower (hk : k ≤ 24) (hr : inHand k j)
    (hh : m + 10000000*(k+1)+1 ≤ 4000*j*(5*d+j)+credit k j) :
    ∃ t > 0, (m:ℝ)/10^9 ≤ savedLower (((k:ℝ)+1)/100) ((d:ℝ)/40) t j := by
  obtain ⟨t,ht,hu⟩ := full_credit hk hr
  have hv : (m:ℝ)+10000000*((k:ℝ)+1)+1 ≤ 4000*(j:ℝ)*(5*d+(j:ℝ))+credit k j := by exact_mod_cast hh
  refine ⟨t,ht,le_max_of_le_left ?_⟩
  unfold harmonicCell
  unfold creditValue at hu
  unfold step at *
  linarith only [hu,hv]

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
