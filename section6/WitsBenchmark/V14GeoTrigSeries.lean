/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoTrig21
public import WitsBenchmark.V14GeoTrigData

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {z x d : ℝ} {j n : ℕ}


theorem freq_pow2 (j n : ℕ) :
    (freq*((j:ℝ)/100))^(n*2) = ((j:ℝ)^2/3825)^n := by
  rw [Nat.mul_comm n 2,pow_mul,mul_pow,freq_sq]
  congr 1
  ring

theorem freq_pow1 (j n : ℕ) :
    (freq*((j:ℝ)/100))^(n*2+1) = ((j:ℝ)^2/3825)^n * (freq*((j:ℝ)/100)) := by
  rw [pow_succ,freq_pow2]

theorem series18 (j : ℕ) :
    1-(freq*((j:ℝ)/100))^2/2+(freq*((j:ℝ)/100))^4/24-(freq*((j:ℝ)/100))^6/720+(freq*((j:ℝ)/100))^8/40320-(freq*((j:ℝ)/100))^10/3628800+(freq*((j:ℝ)/100))^12/479001600-(freq*((j:ℝ)/100))^14/87178291200+(freq*((j:ℝ)/100))^16/20922789888000-(freq*((j:ℝ)/100))^18/6402373705728000 = ((num18 j:ℝ)-sub18 j)/den18 := by
  rw [show (freq*((j:ℝ)/100))^2 = _ from freq_pow2 j 1]
  rw [show (freq*((j:ℝ)/100))^4 = _ from freq_pow2 j 2]
  rw [show (freq*((j:ℝ)/100))^6 = _ from freq_pow2 j 3]
  rw [show (freq*((j:ℝ)/100))^8 = _ from freq_pow2 j 4]
  rw [show (freq*((j:ℝ)/100))^10 = _ from freq_pow2 j 5]
  rw [show (freq*((j:ℝ)/100))^12 = _ from freq_pow2 j 6]
  rw [show (freq*((j:ℝ)/100))^14 = _ from freq_pow2 j 7]
  rw [show (freq*((j:ℝ)/100))^16 = _ from freq_pow2 j 8]
  rw [show (freq*((j:ℝ)/100))^18 = _ from freq_pow2 j 9]
  unfold num18 sub18 den18
  push_cast
  ring

theorem series20 (j : ℕ) :
    1-(freq*((j:ℝ)/100))^2/2+(freq*((j:ℝ)/100))^4/24-(freq*((j:ℝ)/100))^6/720+(freq*((j:ℝ)/100))^8/40320-(freq*((j:ℝ)/100))^10/3628800+(freq*((j:ℝ)/100))^12/479001600-(freq*((j:ℝ)/100))^14/87178291200+(freq*((j:ℝ)/100))^16/20922789888000-(freq*((j:ℝ)/100))^18/6402373705728000+(freq*((j:ℝ)/100))^20/2432902008176640000 = ((num20 j:ℝ)-sub20 j)/den20 := by
  rw [show (freq*((j:ℝ)/100))^2 = _ from freq_pow2 j 1]
  rw [show (freq*((j:ℝ)/100))^4 = _ from freq_pow2 j 2]
  rw [show (freq*((j:ℝ)/100))^6 = _ from freq_pow2 j 3]
  rw [show (freq*((j:ℝ)/100))^8 = _ from freq_pow2 j 4]
  rw [show (freq*((j:ℝ)/100))^10 = _ from freq_pow2 j 5]
  rw [show (freq*((j:ℝ)/100))^12 = _ from freq_pow2 j 6]
  rw [show (freq*((j:ℝ)/100))^14 = _ from freq_pow2 j 7]
  rw [show (freq*((j:ℝ)/100))^16 = _ from freq_pow2 j 8]
  rw [show (freq*((j:ℝ)/100))^18 = _ from freq_pow2 j 9]
  rw [show (freq*((j:ℝ)/100))^20 = _ from freq_pow2 j 10]
  unfold num20 sub20 den20
  push_cast
  ring

theorem series21 (j : ℕ) :
    (freq*((j:ℝ)/100))-(freq*((j:ℝ)/100))^3/6+(freq*((j:ℝ)/100))^5/120-(freq*((j:ℝ)/100))^7/5040+(freq*((j:ℝ)/100))^9/362880-(freq*((j:ℝ)/100))^11/39916800+(freq*((j:ℝ)/100))^13/6227020800-(freq*((j:ℝ)/100))^15/1307674368000+(freq*((j:ℝ)/100))^17/355687428096000-(freq*((j:ℝ)/100))^19/121645100408832000+(freq*((j:ℝ)/100))^21/51090942171709440000 = ((num21 j:ℝ)-sub21 j)/den21*freq := by
  rw [show (freq*((j:ℝ)/100))^3 = _ from freq_pow1 j 1]
  rw [show (freq*((j:ℝ)/100))^5 = _ from freq_pow1 j 2]
  rw [show (freq*((j:ℝ)/100))^7 = _ from freq_pow1 j 3]
  rw [show (freq*((j:ℝ)/100))^9 = _ from freq_pow1 j 4]
  rw [show (freq*((j:ℝ)/100))^11 = _ from freq_pow1 j 5]
  rw [show (freq*((j:ℝ)/100))^13 = _ from freq_pow1 j 6]
  rw [show (freq*((j:ℝ)/100))^15 = _ from freq_pow1 j 7]
  rw [show (freq*((j:ℝ)/100))^17 = _ from freq_pow1 j 8]
  rw [show (freq*((j:ℝ)/100))^19 = _ from freq_pow1 j 9]
  rw [show (freq*((j:ℝ)/100))^21 = _ from freq_pow1 j 10]
  unfold num21 sub21 den21
  push_cast
  ring

end Wits.Gaussian.V14.Geo
