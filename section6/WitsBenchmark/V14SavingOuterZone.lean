/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterBell_M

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

namespace Calc
open Saving.Hard.Price Saving.Hard.Price.Acc
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

variable {i d m n : ℕ} {R S : F} {U V : ℝ}

theorem small_tail (hi : 0 < i) : 0 ≤ capTail (pt i) := by
  have hh := positive_bell (pt i)
  unfold capTail
  have he : 0 ≤ pt i := by unfold pt;positivity
  positivity

theorem zone_val (hr : U ≤ R.val) (hs : V ≤ S.val) (hd : d < tick m) :
    lateCap U V (pt d) m ≤ (zone R S d (tick m)).val := by
  have hh : 0 < tick m-d := by omega
  have hm : 0 < tick m := by omega
  rw [lateCap,←tick_value,←delta_val hd.le,zone,val_plus,val_times,val_times]
  exact add_le_add (mul_le_mul hr (tail_price hm) (small_tail hm) (nonneg _))
    (mul_le_mul hs (tail_price hh) (small_tail hh) (nonneg _))

theorem triple_val (hr : U ≤ R.val) (hs : V ≤ S.val) (hd : d < tick m)
    (hm : m ≤ n) (hn : tick n < i) :
    feeCap U V (pt d) (pt i) m n ≤ (triple R S d i (tick m) (tick n)).val := by
  have ht : tick m ≤ tick n := by unfold tick;omega
  have hh : capTail (pt i-obs m) ≤ (tailPrice (i-tick m)).val := by
    rw [←tick_value,←delta_val (ht.trans hn.le)]
    exact tail_price (by omega)
  have hk : capTail (pt i-obs n) ≤ (tailPrice (i-tick n)).val := by
    rw [←tick_value,←delta_val hn.le]
    exact tail_price (by omega)
  simp only [feeCap,triple,val_plus,val_times,show (g 750).val=0.75 by rw [val_g];norm_num,
    show (g 250).val=0.25 by rw [val_g];norm_num]
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num))
    (mul_le_mul_of_nonneg_left hk (by norm_num)))
    (mul_le_mul_of_nonneg_left (zone_val hr hs hd) (by norm_num)))
    (mul_le_mul_of_nonneg_left (zone_val hr hs (hd.trans_le ht)) (by norm_num))

end Calc

end Wits.Gaussian.V14.Geo.OuterTrial
