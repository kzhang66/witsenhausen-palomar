/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgePairWeights
public import WitsBenchmark.V14BridgeMatrixRowsPrice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
variable {u l v : ℝ} {i : Bool} {j : Bin}

theorem low_decreases (i : Bool) (v z : ℝ) (hu : 0 ≤ u) (hl : u ≤ l) :
    lowTerm i l v z ≤ lowTerm i u v z :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rate_down (floor_positive i z) (phi_pos v _) hu hl) (by norm_num)) (sq_nonneg _)

theorem volume_discount (j : Bin) (i : Bool) (v z : ℝ) (hu : 0 ≤ u) (hl : u ≤ amount j.val) :
    0.99987 * blend (mix j) (highTerm i (shareStart j) v z) (highTerm i (shareEnd j) v z) ≤
      highTerm i u v z := by
  obtain ⟨ha,hb,hc,ht,he⟩ := mix_ok j
  have hd : 0 < (highWindow i).density (z-0.005) :=
    mul_pos (rates_ok i).1 (phi_pos _ _)
  have hf := phi_pos v (z-0.005)
  have hh := mix_rate hd hf ha hb.le hc ht
  rw [he] at hh
  have hp := hh.trans (rate_down hd hf hu hl)
  have hm := mul_le_mul_of_nonneg_right hp (sq_nonneg (max 0 (v-(rates i).G)))
  unfold highTerm harmonic blend
  unfold blend at hm
  linarith only [hm]

def budgetQuote (j : Bin) (i : Bool) (x v : ℝ) :=
  classical.k^2*(v-x)^2 + 0.99987*blend (mix j)
    (bill 47 0.01 600 (highTerm i (shareStart j) v))
    (bill 47 0.01 600 (highTerm i (shareEnd j) v))

theorem budget_lower (i : Bool) (j : Bin) (x : ℝ) (hl : shareHi j ≤ amount j.val)
    (hv : v ∈ Icc (49.5:ℝ) 59) :
    budgetQuote j i x v ≤ testPrice true (highWindow i) (shareHi j) x v := by
  apply le_trans _ (high_quote i x (shareHi_nonnegative j) hv)
  unfold budgetQuote highQuote
  apply add_le_add le_rfl
  unfold blend bill
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => volume_discount j i v _ (shareHi_nonnegative j) hl

theorem lower_quote (i : Bool) (x : ℝ) (hl : shareLo ≤ shareAll)
    (hv : v ∈ Icc (44.49:ℝ) 49.5) :
    lowQuote i shareAll x v ≤ testPrice true (lowWindow i) shareLo x v := by
  apply le_trans _ (low_quote i x shareLo_nonnegative hv)
  exact add_le_add le_rfl (Finset.sum_le_sum fun _ _ => low_decreases i v _ shareLo_nonnegative hl)
end Wits.Gaussian.V14.RayProof.Midpoint
