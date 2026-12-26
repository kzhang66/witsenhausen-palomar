/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RaySample
public import WitsBenchmark.V14RayBell_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Parameters Reference Central Outer Signal Packet Source Estimate
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t : ℝ} {j : Bin} {n r : ℕ} {i : Bool} {p q : Row}

def unitPay : ℝ := C / (10^33 * (D:ℝ))
def smaller (p q : Row) (n r : ℕ) := min (val p n r) (val q n r)

theorem single (hn : n < 5000) (ht : t ∈ Icc (0:ℝ) 1) {p' q' : Row}
    (ha : ∀ r ≤ 1, blend t (smaller p q n r) (smaller p' q' n r) / 2500000000 ≤
      nodePrice j (scoreLow i) (scoreHigh i j) n (left (n+r))) :
    unitPay * blend t (pair p q n) (pair p' q' n) ≤
      lowerCell j (scoreLow i) (scoreHigh i j) n := by
  have h₀ := ha 0 (by decide)
  have h₁ := ha 1 le_rfl
  have hp := price_le hn h₀ h₁
  have hnn (r : ℕ) : 0 ≤ blend t (smaller p q n r) (smaller p' q' n r) / 2500000000 := by
    have ha := ht.1
    have hb := sub_nonneg.mpr ht.2
    unfold blend
    positivity
  refine le_trans ?_ (mul_le_mul (density_le n) (hp.trans (le_max_right 0 _))
    (div_nonneg (add_nonneg (mul_nonneg (by positivity) (hnn 0))
      (mul_nonneg (by positivity) (hnn 1))) (by norm_num)) ?_)
  · unfold unitPay D pair blend smaller C
    push_cast
    exact le_of_eq (by ring)
  exact mul_nonneg (by norm_num) (gaussianPDFReal_nonneg ..)

theorem plain {p' : Row} (hn : n < 5000) (ht : t ∈ Icc (0:ℝ) 1)
    (ha : ∀ r ≤ 1, blend t (val p n r) (val p' n r) / 2500000000 ≤
      nodePrice j (scoreLow i) (scoreHigh i j) n (left (n+r))) :
    unitPay * blend t (pair p p n) (pair p' p' n) ≤
      lowerCell j (scoreLow i) (scoreHigh i j) n := by
  apply single hn ht
  simpa only [smaller,min_self] using ha

theorem both {p' q' : Row} (hn : n < 5000) (ht : t ∈ Icc (0:ℝ) 1)
    (ha : tracks (scoreLow i) n t p p') (hb : tracks (scoreHigh i j) n t q q') (hj : j.val < 1000) :
    unitPay * blend t (pair p q n) (pair p' q' n) ≤
      lowerCell j (scoreLow i) (scoreHigh i j) n := by
  apply single hn ht
  intro r hr
  have h₀ := (div_le_div_of_nonneg_right (blend_mono ht
    (Nat.cast_le.mpr (min_le_left (val p n r) (val q n r)))
    (Nat.cast_le.mpr (min_le_left (val p' n r) (val q' n r)))) (by norm_num : (0:ℝ) ≤ 2500000000)).trans (ha r hr)
  have h₁ := (div_le_div_of_nonneg_right (blend_mono ht
    (Nat.cast_le.mpr (min_le_right (val p n r) (val q n r)))
    (Nat.cast_le.mpr (min_le_right (val p' n r) (val q' n r)))) (by norm_num : (0:ℝ) ≤ 2500000000)).trans (hb r hr)
  rw [nodePrice,if_pos hj]
  split_ifs
  · exact h₀
  · exact le_min h₀ h₁
  · exact h₁

theorem early_cell (h : Knots i) (hn : n < 5000) (hj : j.val < 90) :
    unitPay * blend (mix j) (act (L i) (H i (j.val/10)) j.val n)
      (act (L i) (H i (j.val/10+1)) j.val n) ≤
      lowerCell j (scoreLow i) (scoreHigh i j) n := by
  have ht := (mix_ok j).2.2.2.1
  have hb := tracks_early h hn hj
  have hj' : j.val < 1000 := by omega
  unfold act
  split_ifs with h₀ h₁
  · apply plain hn ht
    simp only [nodePrice,if_pos h₀]
    exact tracks_low h (by omega) _
  · exact both hn ht (tracks_low h (by omega) _) hb hj'
  · apply plain hn ht
    simp only [nodePrice,if_neg h₀,if_pos hj',if_neg h₁]
    exact hb

theorem mid_cell (h : Knots i) (hn : n < 5000) (hj : 90 ≤ j.val) (hk : j.val < 1000) :
    unitPay * mid (L i) (H i 9) n ≤ lowerCell j (scoreLow i) (scoreHigh i j) n := by
  have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hb := tracks_late h hn hj
  rw [←blend_fix 0 ((mid (L i) (H i 9) n):ℝ)]
  unfold mid
  split_ifs with h₀
  · exact both hn ht (tracks_low h h₀ _) hb hk
  · apply plain hn ht
    simp only [nodePrice,if_neg (show ¬n < j.val by omega),if_pos hk,if_neg (show ¬n = j.val by omega)]
    exact hb

theorem last_cell (h : Knots i) (hn : n < 1000) (hj : j.val = 1000) :
    unitPay * pair (L i) (L i) n ≤ lowerCell j (scoreLow i) (scoreHigh i j) n := by
  have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  rw [←blend_fix 0 ((pair (L i) (L i) n):ℝ)]
  apply plain (by omega) ht
  simp only [nodePrice,if_pos (show n < j.val by omega)]
  exact tracks_low h hn _
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
