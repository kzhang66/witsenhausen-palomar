/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterConditions
public import WitsBenchmark.V14NewRapidRows60Grid
public import WitsBenchmark.V14SavingHGroup

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
set_option maxHeartbeats 21000000
set_option maxRecDepth 35000
set_option Elab.async false
namespace Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows60Binary
open Parameters Local Local.Low Trace Packet
variable {l r x i h t e w n g : ℕ} {d : ℝ}

def broad (l r x h : ℕ) : ℕ := max (3000+r-2*x) (2*(x+h)-(3000+l))
def termRange (l r w e h t : ℕ) : ℕ :=
  let x := e+h*t
  scaledH (rSmall (reachTo 0 x h)) (rSmall (broad l r x h)) w

theorem range_tick (hl : (l:ℝ)/500 ≤ d) (hr : d ≤ (r:ℝ)/500)
    (hx : x ≤ i) (hi : i ≤ x+h) :
    |d-tick i| ≤ (broad l r x h:ℝ)/500 := by
  have hl' : 3000+(r:ℝ) ≤ broad l r x h+2*(i:ℝ) := by
    exact_mod_cast (show 3000+r ≤ broad l r x h+2*i by unfold broad;omega)
  have hr' : 2*(i:ℝ) ≤ broad l r x h+(3000+(l:ℝ)) := by
    exact_mod_cast (show 2*i ≤ broad l r x h+(3000+l) by unfold broad;omega)
  rw [abs_le,tick]
  constructor <;> linarith only [hl,hr,hl',hr']

theorem range_fee (hl : (l:ℝ)/500 ≤ d) (hr : d ≤ (r:ℝ)/500)
    (hi : e+h*t ≤ i) (hi' : i < e+h*t+h) :
    readQ (termRange l r w e h t) ≤ short d (payment w) i := by
  have h₁ := pair_floor 0 hi hi'
  rw [Nat.cast_zero,zero_div] at h₁
  have h₂ : readQ (rSmall (broad l r (e+h*t) h)) ≤ floorPdf d (tick i) (tick (i+1)) :=
    le_min (point_low _ (range_tick hl hr hi hi'.le))
      (point_low _ (range_tick hl hr (by omega) hi'))
  exact (int_harm _ _ _).trans
    (Charge.harmonic_mono (qnn _) (mul_nonneg (by unfold payment;positivity) (qnn _)) h₁
      (mul_le_mul_of_nonneg_left h₂ (by unfold payment;positivity)))

theorem range_sum (hl : (l:ℝ)/500 ≤ d) (hr : d ≤ (r:ℝ)/500) (w e h n : ℕ) :
    (h:ℝ)*readQ (blockTotal (termRange l r w e h) n) ≤
      ∑ i ∈ Finset.range (e+h*n), short d (payment w) i := by
  induction n with
  | zero =>
    simp only [blockTotal,readQ,Nat.cast_zero,zero_div,mul_zero]
    exact Finset.sum_nonneg fun i _ => all_pos _ _ _
  | succ n ih =>
    rw [blockTotal,read_add,mul_add,Nat.mul_succ,← Nat.add_assoc,Finset.sum_range_add]
    apply add_le_add ih
    rw [← nsmul_eq_mul,← Finset.card_range h,← Finset.sum_const,Finset.card_range]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    apply range_fee hl hr <;> omega

theorem range_price (hl : (l:ℝ)/500 ≤ d) (hr : d ≤ (r:ℝ)/500)
    (hu : e+h*n ≤ 5000) (hg : blockTotal (termRange l r w e h) n = g) :
    (h:ℝ)*readQ g/250 ≤ shortSum d (payment w) := by
  rw [← hg,shortSum,← Finset.mul_sum,one_div,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine (range_sum hl hr w e h n).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hu) fun i _ _ => all_pos _ _ _

end Wits.Gaussian.V14.Saving.Hard.Price.Acc.Rows60Binary

namespace Wits.Gaussian.V14.Geo.OuterTrial.Rows60
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
open Saving.Hard.Price.Acc Saving.Hard.Price.Acc.Rows60Binary
variable {p : Parameters} {s i j k l r w e h n g a K : ℕ}
variable {m L β ξ c y v : ℝ} {next : Bool}

theorem risk_floor (ha : a ≤ i) (hl : (l:ℝ)/500 ≤ node i+0.05)
    (hr : node i+0.05 ≤ (r:ℝ)/500) (hw : 0 < w)
    (hu : e+h*n ≤ 5000) (hg : blockTotal (termRange l r w e h) n = g)
    (hK : floorV K * payment w + 0.22 ≤ (node a)^2*((h:ℝ)*readQ g/250))
    (hn : Necessary p next s i j k m L β ξ c y v) : K ≤ k := by
  have hρ : capRisk s j ≤ 0.22 := by
    apply le_trans (min_le_left _ _)
    unfold firstCap
    split_ifs <;> norm_num
  have hw' : 0 < payment w := by unfold payment;positivity
  have h₀ : node a ≤ node i := by unfold node;gcongr
  have h₁ := mul_le_mul (pow_le_pow_left₀ (by unfold node;positivity) h₀ 2)
    (range_price hl hr hu hg) (by unfold readQ;positivity) (sq_nonneg _)
  have hv : floorV K ≤ binaryFloor (capRisk s j) (payment w) i := by
    rw [binaryFloor,le_div_iff₀ hw',le_sub_iff_add_le]
    exact (add_le_add le_rfl hρ).trans (hK.trans h₁)
  have hh := hv.trans_lt (hn.binary _ hw')
  unfold floorV at hh
  have hx : K < k+1 := by
    exact_mod_cast (show (K:ℝ) < (k:ℝ)+1 by linarith only [hh])
  omega

theorem first_ten (hi : i ≤ 110)
    (hn : Necessary p next s i j k m L β ξ c y v) : 55 ≤ k := by
  have hi' := hn.indices.2.1
  have h₁ : (101:ℝ) ≤ i := by exact_mod_cast hi'
  have h₂ : (i:ℝ) ≤ 110 := by exact_mod_cast hi
  refine risk_floor (l:=1287) (r:=1400) (w:=500000000000000000)
    (e:=1150) (h:=16) (n:=100) (g:=121570028607503784347285448060014)
    hi' ?_ ?_ (by decide) (by decide) (by decide +kernel) ?_ hn
  · unfold node
    norm_num
    linarith only [h₁]
  · unfold node
    norm_num
    linarith only [h₂]
  · norm_num [floorV,payment,node,readQ,Saving.Hard.Price.Acc.Q]

end Wits.Gaussian.V14.Geo.OuterTrial.Rows60
