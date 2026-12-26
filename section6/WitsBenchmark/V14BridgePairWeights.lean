/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgePairDiscount

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint
open Parameters Reference Allocation SplitTotals Packet Signal
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
def groupStart (j : Bin) := 10 * min (j.val / 10) 99
def raw (n : ℕ) := (weights[n]?).getD 0
def amount (n : ℕ) := (raw n : ℝ) / 10^33
def shareStart (j : Bin) := amount (groupStart j)
def shareEnd (j : Bin) := amount (groupStart j + 10)
def mix (j : Bin) := (shareStart j-amount j.val)/(shareStart j-shareEnd j)
def shareAll := 63541143410104 / (10:ℝ)^33

theorem skip_blocks (n k : ℕ) (l : List ℕ) (hk : k ≤ n)
    (h : checkBlocks n l = true) : checkBlocks (n-k) (l.drop (10*k)) = true := by
  induction k generalizing n l with
  | zero => simpa using h
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hh := (Bool.and_eq_true_iff.mp (show (_ && checkBlocks n (l.drop 10)) = true from h)).2
      have ht := ih n (l.drop 10) (by omega) hh
      rwa [List.drop_drop,show 10+10*k = 10*(k+1) by omega,
        show n-k = n+1-(k+1) by omega] at ht

theorem block_k (j : Bin) :
    0 < raw (groupStart j+10) ∧ raw (groupStart j+10) < raw (groupStart j) ∧
    1000*raw (groupStart j) < 1022*raw (groupStart j+10) ∧
    raw (groupStart j+10) ≤ raw j.val ∧ raw j.val ≤ raw (groupStart j) := by
  let k := min (j.val/10) 99
  have hv : k ≤ 99 := min_le_right .. 
  have he : groupStart j ≤ j.val ∧ j.val ≤ groupStart j+10 := by unfold groupStart;omega
  have h := skip_blocks 100 k weights (by omega) weights_verified
  rw [show 100-k = (99-k)+1 by omega,checkBlocks] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.headD_eq_head?_getD,List.head?_eq_getElem?,
    List.getElem?_drop,Nat.add_zero] at h
  obtain ⟨⟨⟨h₁,h₂,h₃⟩,hall⟩,_⟩ := h
  refine ⟨h₁,h₂,h₃,?_⟩
  rcases he.2.eq_or_lt with h4 | h4
  · rw [show raw j.val = raw (groupStart j+10) from congrArg raw h4]
    exact ⟨le_rfl,h₂.le⟩
  have hm : raw j.val ∈ (weights.drop (10*k)).take 10 := by
    have ht : weights.length = 1001 := by decide +kernel
    have hl : j.val - groupStart j < 10 := by omega
    apply List.mem_of_getElem? (i:=j.val - groupStart j)
    rw [List.getElem?_take,if_pos hl,List.getElem?_drop,
      show 10*k+(j.val-groupStart j) = j.val from Nat.add_sub_of_le he.1]
    unfold raw
    rw [List.getElem?_eq_getElem (show j.val < weights.length by rw [ht];exact j.isLt)]
    rfl
  exact of_decide_eq_true (List.all_eq_true.mp hall _ hm)

theorem mix_ok (j : Bin) :
    0 < shareEnd j ∧ shareEnd j < shareStart j ∧ shareStart j ≤ 1.022 * shareEnd j ∧
    mix j ∈ Icc (0:ℝ) 1 ∧ blend (mix j) (shareStart j) (shareEnd j) = amount j.val := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := block_k j
  have hd : (0:ℝ) < 10^33 := by norm_num
  have h₆ : shareEnd j < shareStart j := div_lt_div_of_pos_right (Nat.cast_lt.mpr h₂) hd
  have h₇ : shareEnd j ≤ amount j.val := div_le_div_of_nonneg_right (Nat.cast_le.mpr h₄) hd.le
  have h₈ : amount j.val ≤ shareStart j := div_le_div_of_nonneg_right (Nat.cast_le.mpr h₅) hd.le
  have h₉ := sub_pos.mpr h₆
  refine ⟨div_pos (Nat.cast_pos.mpr h₁) hd,h₆,?_,⟨div_nonneg (sub_nonneg.mpr h₈) h₉.le,
    (div_le_one h₉).mpr (sub_le_sub_left h₇ _)⟩,?_⟩
  · have h : (1000:ℝ)*raw (groupStart j) < 1022*raw (groupStart j+10) := by exact_mod_cast h₃
    unfold shareStart shareEnd amount
    linarith only [h]
  unfold blend mix
  field_simp
  ring
end Wits.Gaussian.V14.RayProof.Midpoint
