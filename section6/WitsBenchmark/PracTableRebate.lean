/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMixedFinal
public import WitsBenchmark.PracRatioGrid

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 6000
variable {s N i j : ℕ}

def cutoff (s N i : ℕ) := max (3/gap (s-1))
  (gap (s+1)*distanceCap (point N i) (point N (i+1))-3/gap (s+1))

def factorG (s N i : ℕ) := ⌊(unit:ℝ)*rebate (cutoff s N i)⌋₊

theorem cutoff_cap (hs : 88 ≤ s) (hS : s ≤ 200) (hi : i < N) :
    0 ≤ cutoff s N i ∧ cutoff s N i ≤ 10 := by
  have hp : 3 ≤ gap (s-1) := by
    have hh : (87:ℝ) ≤ ↑(s-1:ℕ) := by exact_mod_cast (show 87 ≤ s-1 by omega)
    unfold gap;linarith only [hh]
  have hv : 0 < gap (s+1) := gap_pos (by omega)
  have ha : gap (s+1) ≤ 10 := by
    have hh : (↑(s+1):ℝ) ≤ 201 := by exact_mod_cast (show s+1 ≤ 201 by omega)
    unfold gap;linarith only [hh]
  have hu : distanceCap (point N i) (point N (i+1)) ≤ 1 := by
    have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [top_real hi]
    exact pow_le_one₀ (by positivity) ((div_le_one hn).mpr (by exact_mod_cast top_limit hi))
  have ht := lt_of_lt_of_le (by norm_num : (0:ℝ)<3) hp
  refine ⟨le_max_of_le_left (by positivity),max_le ?_ ?_⟩
  · rw [div_le_iff₀ ht];linarith
  linarith only [div_pos (by norm_num : (0:ℝ)<3) hv,mul_le_mul_of_nonneg_left hu hv.le,ha]

theorem cutoff_floor (hs : 88 ≤ s) (hS : s ≤ 200) (hi : i < N) :
    amount (factorG s N i) ≤ rebate (cutoff s N i) := by
  obtain ⟨h1,h2⟩ := cutoff_cap hs hS hi
  rw [amount,factorG,div_le_iff₀ unit_r,mul_comm _ (unit:ℝ)]
  exact Nat.floor_le (mul_nonneg unit_r.le (rebate_pos h1 h2))

theorem limit_dominates (hs : 88 ≤ s) (ha : gap (s-1) ≤ a)
    (hb : b ≤ gap (s+1)) (hab : a ≤ b) (ht : t ∈ Icc (point N i) (point N (i+1))) :
    limit a b t ≤ cutoff s N i := by
  have hu := gap_pos (show 0 < s-1 by omega)
  have hv := hu.trans_le ha
  refine (limit_cell hv hab ht).trans (max_le_max ?_ ?_)
  · exact div_le_div_of_nonneg_left (by norm_num) hu ha
  exact sub_le_sub (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
    (div_le_div_of_nonneg_left (by norm_num) (hv.trans_le hab) hb)

theorem left_weight (hs : 88 ≤ s) (hg : gap (s-1) ≤ g) (hi : i < N)
    (ht : t ∈ Icc (point N i) (point N (i+1))) :
    massW s N i ≤ ladder (g*t) := by
  rw [weight_exact _ _ (by omega : 0 < N)]
  have hp := gap_pos (show 0 < s-1 by omega)
  have hl := (cell_bounds hi).1
  exact ladder_order (mul_nonneg hp.le hl) (mul_le_mul hg ht.1 hl (hp.le.trans hg))

theorem right_weight (hs : 88 ≤ s) (hg : gap (s-1) ≤ g) (hi : i < N)
    (ht : t ∈ Icc (point N i) (point N (i+1))) :
    massW s N (N-1-i) ≤ ladder (g*(1-t)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh (j : ℕ) (hj : j ≤ N) : point N (N-j) = 1-point N j := by
    rw [point,point,Nat.cast_sub hj];field_simp
  apply left_weight hs hg (by omega)
  rw [show N-1-i+1=N-i by omega,show N-1-i=N-(i+1) by omega,hh _ hi,hh _ hi.le]
  exact ⟨sub_le_sub_left ht.2 _,sub_le_sub_left ht.1 _⟩

end Wits.Gaussian.Local.Table
