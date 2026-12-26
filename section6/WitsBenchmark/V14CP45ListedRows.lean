/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayFinite
public import WitsBenchmark.V14BridgeCapCheck
public import WitsBenchmark.V14BridgeMatrixBoth_T

@[expose] public section

/-!
The published split tables contain integer prices at scale 10^43. A lower
bound at scale 10^33 alone does not imply representation by either table.
Recover sufficient headroom using the sharper Gaussian normalizer before
rounding the source integrals. The compact knot and split certificates
themselves are unchanged.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact.Listed
open Parameters Reference Central Outer Signal Packet Source Estimate
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000
set_option Elab.async false
variable {x a b c d t : ℝ} {j : Bin} {n r : ℕ} {i : Bool} {p q : Row}

/-- A rational uniform gain on the source-density lower estimate. -/
def uplift : ℝ := 1.0000000001

theorem uplift_pos : 0 < uplift := by norm_num [uplift]

theorem scaled_density (n : ℕ) :
    uplift * (C / (5*10^42:ℝ) * mass n) ≤ 0.001 * dens classical (center n) := by
  have hc : uplift * (398942280/10^9) ≤ unitFactor := by
    refine le_trans ?_ Rule.precise_constant.2.1
    norm_num [Rule.C,Rule.S,uplift]
  have hw := mul_le_mul hc (mass_le n) (by unfold units; positivity)
    (le_trans (by norm_num [uplift]) hc)
  unfold units Estimate.scale at hw
  push_cast at hw
  rw [Debit.dens_eq (p:=classical) rfl]
  unfold C
  push_cast
  unfold unitFactor at hw
  linarith only [hw]

/- Preserve the extra factor in the low, mixed and high source cells.
   The cases follow V14RayCell and V14RayFinite. -/
theorem single (hn : n < 5000) (ht : t ∈ Icc (0:ℝ) 1) {p' q' : Row}
    (ha : ∀ r ≤ 1, blend t (smaller p q n r) (smaller p' q' n r) / 2500000000 ≤
      nodePrice j (scoreLow i) (scoreHigh i j) n (left (n+r))) :
    uplift * unitPay * blend t (pair p q n) (pair p' q' n) ≤
      lowerCell j (scoreLow i) (scoreHigh i j) n := by
  have h₀ := ha 0 (by decide)
  have h₁ := ha 1 le_rfl
  have hp := price_le hn h₀ h₁
  have hnn (r : ℕ) : 0 ≤ blend t (smaller p q n r) (smaller p' q' n r) / 2500000000 := by
    have ha := ht.1
    have hb := sub_nonneg.mpr ht.2
    unfold blend
    positivity
  refine le_trans ?_ (mul_le_mul (scaled_density n) (hp.trans (le_max_right 0 _))
    (div_nonneg (add_nonneg (mul_nonneg (by positivity) (hnn 0))
      (mul_nonneg (by positivity) (hnn 1))) (by norm_num)) ?_)
  · unfold unitPay D pair blend smaller C uplift
    push_cast
    exact le_of_eq (by ring)
  exact mul_nonneg (by norm_num) (gaussianPDFReal_nonneg ..)

theorem plain {p' : Row} (hn : n < 5000) (ht : t ∈ Icc (0:ℝ) 1)
    (ha : ∀ r ≤ 1, blend t (val p n r) (val p' n r) / 2500000000 ≤
      nodePrice j (scoreLow i) (scoreHigh i j) n (left (n+r))) :
    uplift * unitPay * blend t (pair p p n) (pair p' p' n) ≤
      lowerCell j (scoreLow i) (scoreHigh i j) n := by
  apply single hn ht
  simpa only [smaller,min_self] using ha

theorem both {p' q' : Row} (hn : n < 5000) (ht : t ∈ Icc (0:ℝ) 1)
    (ha : tracks (scoreLow i) n t p p') (hb : tracks (scoreHigh i j) n t q q') (hj : j.val < 1000) :
    uplift * unitPay * blend t (pair p q n) (pair p' q' n) ≤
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
    uplift * unitPay * blend (mix j) (act (L i) (H i (j.val/10)) j.val n)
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
    uplift * unitPay * mid (L i) (H i 9) n ≤ lowerCell j (scoreLow i) (scoreHigh i j) n := by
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
    uplift * unitPay * pair (L i) (L i) n ≤ lowerCell j (scoreLow i) (scoreHigh i j) n := by
  have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  rw [←blend_fix 0 ((pair (L i) (L i) n):ℝ)]
  apply plain (by omega) ht
  simp only [nodePrice,if_pos (show n < j.val by omega)]
  exact tracks_low h hn _
open Finset

theorem before (h : Knots i) (hj : j.val < 90) :
    uplift * ((target i:ℝ)/10^33) ≤ total i j := by
  have h₀ := passes_near i hj
  unfold okNear cost at h₀
  rw [near_eq,near_eq,tail_eq _ _ (show j.val/10 ≤ 9 by omega),
    tail_eq _ _ (show j.val/10+1 ≤ 9 by omega),←act_sum hj,←act_sum hj,←group_lt hj] at h₀
  refine (mul_le_mul_of_nonneg_left (mix_le (j:=j) h₀) uplift_pos.le).trans (le_trans ?_ (cutoff (by decide : 5000 ≤ 6000) j i))
  rw [←mul_assoc uplift, Nat.cast_sum,Nat.cast_sum,blend,mul_sum,mul_sum,←sum_add_distrib,mul_sum]
  exact sum_le_sum fun n hn => early_cell h (mem_range.mp hn) hj

theorem between (h : Knots i) (hj : 90 ≤ j.val) (hk : j.val < 1000) :
    uplift * ((target i:ℝ)/10^33) ≤ total i j := by
  have h₀ := passes_far i
  unfold okFar at h₀
  rw [decide_eq_true_eq,fold_eq] at h₀
  refine (mul_le_mul_of_nonneg_left (fixed_le h₀) uplift_pos.le).trans (le_trans ?_ (cutoff (by decide : 5000 ≤ 6000) j i))
  rw [←mul_assoc uplift, Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro n hn
  have hx := mem_range.mp hn
  simp only [duo_eq hx]
  exact mid_cell h hx hj hk

theorem final_bin (h : Knots i) (hj : j.val = 1000) :
    uplift * ((target i:ℝ)/10^33) ≤ total i j := by
  have h₀ := passes_last i
  unfold okLast at h₀
  rw [decide_eq_true_eq,fold_eq] at h₀
  refine (mul_le_mul_of_nonneg_left (fixed_le h₀) uplift_pos.le).trans (le_trans ?_ (cutoff (by decide : 1000 ≤ 6000) j i))
  rw [←mul_assoc uplift, Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro n hn
  have hx := mem_range.mp hn
  rw [duo_eq (show n < 5000 by omega)]
  exact last_cell h hx hj

theorem total_bound (h : Knots i) (j : Bin) : uplift * ((target i:ℝ)/10^33) ≤ total i j := by
  by_cases hj : j.val < 90
  · exact before h hj
  by_cases hk : j.val < 1000
  · exact between h (by omega) hk
  have hx : j.val < 1001 := j.isLt
  exact final_bin h (by omega)

open Allocation SplitTotals
variable {T : ℝ → ℝ}

/-- Exact minima, in the unit of the list entries. -/
def least : Bool → ℕ
  | false => 215032505884462817797
  | true => 215579882837849069326

theorem covers_floor (i : Bool) :
    (least i:ℝ)/10^43 < uplift * ((target i:ℝ)/10^33) := by
  cases i <;> norm_num [least,uplift,target]

theorem full_area (h : Knots i) (j : Bin) :
    (least i:ℝ)/10^43 < area i j :=
  (covers_floor i).trans_le ((total_bound h j).trans (area_bound i j))

theorem both_directions (h : Knots i) (s : Bool) :
    covers s (outward (lowWindow i) s) (outward (highWindow i) s) ((least i:ℝ)/10^43) := by
  have hp : 0 < (least i:ℝ)/10^43 := by cases i <;> norm_num [least]
  have hc := grid_covers hp (from_areas Estimate.mass_caps (fun j => (full_area h j).le))
  cases s
  · intro j
    obtain ⟨f,hh⟩ := hc j
    exact ⟨_,mirror_minorant measurableSet_Icc measurableSet_Icc hh⟩
  exact hc

theorem physical_side (ht : T ∈ classical.canonical) (h : Knots i)
    {s : Bool} (hb : bands s T i) :
    (least i:ℝ)/10^43 ≤ exactTail T s :=
  by_bins ht (valid_both hb).1 (valid_both hb).2 (both_directions h s)

theorem first_row (ht : T ∈ classical.canonical) (h : Knots false)
    (hb : ∀ s, bands s T false) : TwoPass.comparisons T row1 :=
  by_integrals ht exact1 (fun s => physical_side ht h (hb s))

theorem second_row (ht : T ∈ classical.canonical) (h : Knots true)
    (hb : ∀ s, bands s T true) : TwoPass.comparisons T row2 :=
  by_integrals ht exact2 (fun s => physical_side ht h (hb s))


end Wits.Gaussian.V14.RayProof.Midpoint.Compact.Listed
