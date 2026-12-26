/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBids

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

theorem raw_cut (hw : 0 ≤ w) (hx : rawG w s ≤ 0.45) : s < 3.45 := by
  by_contra! he
  rw [rawG,min_eq_right he] at hx
  exact not_le_of_gt (endpoint_row hw).1 hx

theorem raw_low (hw : w ≤ 0.16) (ht : s ≤ 3.45) :
    rawG w s ≤ 0.16 + 0.038905*s^2 := by
  rw [rawG,min_eq_left ht,poly]
  linarith only [mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 1+0.003*s^2),sq_nonneg (s^2)]

theorem raw_active (hw : w ≤ 0.16) (hs : 0 ≤ s) (ht : s ≤ 2.72) :
    rawG w s < 0.45 := by
  linarith only [raw_low hw (ht.trans (by norm_num)),pow_le_pow_left₀ hs ht 2]

theorem raw_close (hw : w ≤ 0.16) (hs : 0 ≤ s) (ht : s ≤ 1.60) :
    rawG w s < 0.260 := by
  linarith only [raw_low hw (ht.trans (by norm_num)),pow_le_pow_left₀ hs ht 2]

theorem raw_far (hw : 0 ≤ w) (hs : 3 ≤ s) : 0.260 < rawG w s := by
  apply lt_of_lt_of_le _ (raw_up hw (by norm_num) hs)
  rw [rawG,min_eq_left (by norm_num : (3:ℝ) ≤ 3.45),poly]
  linarith

def bid (h : ℝ → ℝ) (a x : ℝ) :=
  if R h a < 0.16 then rawG (balance h a) |x-a| else profileD (bin (R h a)) |x-a|

theorem raw_order (hw : 0 ≤ balance h a) (ha : Center (R h) a) (hx : |x-a| ≤ |y-a|) :
    bid h a x ≤ bid h a y := by
  unfold bid
  split
  · exact raw_up hw (abs_nonneg _) hx
  exact d_up ((bin_lower _).trans ha.1.le) (abs_nonneg _) hx

theorem g_distance (hw : 0 ≤ balance h a) (hG : R h a < 0.16) (hx : bid h a x ≤ 0.45) :
    |x-a| < 3.45 := by
  rw [bid,if_pos hG] at hx
  exact raw_cut hw hx

theorem g_strict (hw : 0 ≤ balance h a) (hG : R h a < 0.16)
    (hx : bid h a x ≤ 0.45) (hy : |y-a| < |x-a|) : bid h a y < bid h a x := by
  have hd := g_distance hw hG hx
  rw [bid,bid,if_pos hG,if_pos hG,rawG,rawG,min_eq_left hd.le,min_eq_left (hy.trans hd).le]
  exact g_up hw (abs_nonneg _) hy (hd.le.trans (by norm_num))

theorem change_price (h : ℝ → ℝ) (a x : ℝ) (hc : c ≤ 0.45) :
    min (profileAt h a x) c = min (bid h a x) c := by
  unfold profileAt bid target rawG
  split
  · rw [min_assoc,min_eq_right ((min_le_right _ _).trans hc)]
  rfl

end Wits.Gaussian.Local.Sites
