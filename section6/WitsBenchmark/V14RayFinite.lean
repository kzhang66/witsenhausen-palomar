/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayCell
public import WitsBenchmark.V14RaySuccess

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
open Parameters Reference Central Outer Signal Packet Source Estimate
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
variable {x a b c d t : ℝ} {j : Bin} {n r : ℕ} {i : Bool} {p q : Row}
open Finset

theorem cutoff {N : ℕ} (hn : N ≤ 6000) (j : Bin) (i : Bool) :
    (∑ n ∈ range N, lowerCell j (scoreLow i) (scoreHigh i j) n) ≤ total i j := by
  apply sum_le_sum_of_subset_of_nonneg (range_mono hn)
  intro n _ _
  exact mul_nonneg (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg ..)) (le_max_left ..)

theorem fixed_le {x : ℕ} (h : target i * D ≤ C*x) :
    (target i:ℝ)/10^33 ≤ unitPay * x := by
  have he : (target i:ℝ)*D ≤ (C:ℝ)*x := by exact_mod_cast h
  have hd : (0:ℝ) < D := by norm_num [D]
  unfold unitPay
  field_simp
  linarith only [he]

theorem mix_le {x y : ℕ} (h : criterion i j.val (groupStart j) (groupStart j+10) x y = true) :
    (target i:ℝ)/10^33 ≤ unitPay * blend (mix j) x y := by
  obtain ⟨_,hab,_,hb,ha⟩ := block_k j
  unfold criterion at h
  have h₀ := Nat.cast_le (α:=ℝ) |>.mpr (of_decide_eq_true h)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hab.le,Nat.cast_mul,Nat.cast_add,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hb,Nat.cast_sub ha] at h₀
  have hp : 0 < (raw (groupStart j):ℝ)-raw (groupStart j+10) :=
    sub_pos.mpr (Nat.cast_lt.mpr hab)
  have hd : (0:ℝ) < D := by norm_num [D]
  have hm : mix j = ((raw (groupStart j):ℝ)-raw j.val) /
      ((raw (groupStart j):ℝ)-raw (groupStart j+10)) := by
    unfold mix shareStart shareEnd amount
    rw [←sub_div,←sub_div,div_div_div_cancel_right₀ (by norm_num : (10:ℝ)^33 ≠ 0)]
  rw [hm,unitPay,blend]
  field_simp
  linarith only [h₀]

theorem before (h : Knots i) (hj : j.val < 90) :
    (target i:ℝ)/10^33 ≤ total i j := by
  have h₀ := passes_near i hj
  unfold okNear cost at h₀
  rw [near_eq,near_eq,tail_eq _ _ (show j.val/10 ≤ 9 by omega),
    tail_eq _ _ (show j.val/10+1 ≤ 9 by omega),←act_sum hj,←act_sum hj,←group_lt hj] at h₀
  refine (mix_le (j:=j) h₀).trans (le_trans ?_ (cutoff (by decide : 5000 ≤ 6000) j i))
  rw [Nat.cast_sum,Nat.cast_sum,blend,mul_sum,mul_sum,←sum_add_distrib,mul_sum]
  exact sum_le_sum fun n hn => early_cell h (mem_range.mp hn) hj

theorem between (h : Knots i) (hj : 90 ≤ j.val) (hk : j.val < 1000) :
    (target i:ℝ)/10^33 ≤ total i j := by
  have h₀ := passes_far i
  unfold okFar at h₀
  rw [decide_eq_true_eq,fold_eq] at h₀
  refine (fixed_le h₀).trans (le_trans ?_ (cutoff (by decide : 5000 ≤ 6000) j i))
  rw [Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro n hn
  have hx := mem_range.mp hn
  simp only [duo_eq hx]
  exact mid_cell h hx hj hk

theorem final_bin (h : Knots i) (hj : j.val = 1000) :
    (target i:ℝ)/10^33 ≤ total i j := by
  have h₀ := passes_last i
  unfold okLast at h₀
  rw [decide_eq_true_eq,fold_eq] at h₀
  refine (fixed_le h₀).trans (le_trans ?_ (cutoff (by decide : 1000 ≤ 6000) j i))
  rw [Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro n hn
  have hx := mem_range.mp hn
  rw [duo_eq (show n < 5000 by omega)]
  exact last_cell h hx hj

theorem total_bound (h : Knots i) (j : Bin) : (target i:ℝ)/10^33 ≤ total i j := by
  by_cases hj : j.val < 90
  · exact before h hj
  by_cases hk : j.val < 1000
  · exact between h (by omega) hk
  have hx : j.val < 1001 := j.isLt
  exact final_bin h (by omega)

theorem finite_of_knots (h : ∀ i, Knots i) : FiniteTests := by
  constructor
  · intro j
    apply le_trans _ (total_bound (h false) j)
    norm_num [target]
  · intro j
    apply le_trans _ (total_bound (h true) j)
    norm_num [target]

theorem floor_of_knots (h : ∀ i, Knots i) : FloorTests := guarantee (finite_of_knots h)
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
