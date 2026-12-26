/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoFeeDigits
public import WitsBenchmark.V14GeoObsFast_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

def rightMark (i j : ℕ) := 200*i+signalN i j-50
def leftMark (i j : ℕ) := 200*i+signalN i j+250

theorem left_high (i j : ℕ) (hj : j ≤ 167) : 50*r40 i j ≤ 2*leftMark i j := by
  unfold leftMark signalN r40 a40
  omega

theorem mark_l (i j : ℕ) :
    (r40 i j:ℝ)/40 + (sendTo i j-(j:ℝ)/40) = (leftMark i j:ℝ)/2000 := by
  rw [← signal_exact,r40_eq,leftMark]
  push_cast
  ring

theorem mark_r (i j : ℕ) :
    (((4*i+j:ℕ):ℝ)/40) + (sendTo i j-((j:ℝ)+1)/40) = (rightMark i j:ℝ)/2000 := by
  rw [← signal_exact,rightMark,Nat.cast_sub (by unfold signalN;omega)]
  push_cast
  ring

def stagePrice (i j : ℕ) :=
  priceEffort (4*i+j) (feeR (rightMark i j))+
    priceEffort (r40 i j) (feeL (r40 i j) (leftMark i j))

theorem effort_fast (hp : p.σ=5) (hQ : TailOK) (hi : i ≤ 113) (hj : j ≤ 167) :
    tableBase*(0.04*(rightEffort p (rLeft i j) (sendTo i j-((j:ℝ)+1)/40)+
      leftEffort p (rRight i j) (sendTo i j-(j:ℝ)/40))) ≤ (stagePrice i j:ℝ) := by
  have h1 := round_charge hp hQ (by omega : 4*i+j ≤ 624) (charge_r hp (mark_r i j))
  have h2 := round_charge hp hQ (cap40 hi hj) (charge_l hp hQ (cap40 hi hj)
    (mark_l i j) (left_high i j hj))
  rw [show ((4*i+j:ℕ):ℝ)/40 = rLeft i j by unfold rLeft;push_cast;ring] at h1
  rw [r40_eq] at h2
  rw [stagePrice,Nat.cast_add,mul_add,mul_add]
  exact add_le_add h1 h2

theorem debit_fast (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified)
    (hi : 40 ≤ i) (hi' : i ≤ 113) (hj : 60 ≤ j) (hj' : j ≤ 167)
    {H : ℕ → ℕ} (hH : Ready H j) {old : ℕ} (ho : stripe oldPrice 1250 = old) :
    tableBase*testDebit p i j ≤ ((stagePrice i j + obsBill old H i j:ℕ):ℝ) := by
  have hv := obs_fast hp hQ hs hi hi' hj hj' hH ho
  rw [show (100:ℝ)*prec = tableBase by rw [tableBase,Nat.cast_mul,Nat.cast_ofNat],
    le_div_iff₀ tableBase_pos,mul_comm] at hv
  rw [testDebit,mul_add,Nat.cast_add]
  exact add_le_add (effort_fast hp hQ hi' hj') hv

theorem real_from_digits (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified)
    (hi : 40 ≤ i) (hi' : i ≤ 113) (hj : 60 ≤ j) (hj' : j ≤ 167)
    {H : ℕ → ℕ} (hH : Ready H j) {old : ℕ} (ho : stripe oldPrice 1250 = old)
    {f : ℕ → ℝ} {F : ℕ → ℕ} (h : ∀ n ≤ 80, (F n:ℝ) ≤ 10^18*f n)
    (hm : (m:ℝ) = tableBase*(x+0.0001))
    (hc : m+(stagePrice i j + obsBill old H i j) ≤ sumMoney i j F) :
    x ≤ tableDelta p i j f 0 := by
  have hu := debit_fast hp hQ hs hi hi' hj hj' hH ho
  have ht := sum_money hp hQ hi' hj' h
  have he : (m:ℝ) + ((stagePrice i j+obsBill old H i j:ℕ):ℝ) ≤ sumMoney i j F := by
    exact_mod_cast hc
  apply le_of_mul_le_mul_left _ tableBase_pos
  unfold tableDelta
  linarith only [ht,he,hu,hm]

end Wits.Gaussian.V14.Geo
