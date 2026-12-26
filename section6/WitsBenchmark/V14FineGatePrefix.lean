/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14FineGateCount

@[expose] public section

open Finset
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate
open GateCount Saving.Near
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option Elab.async false

def firstJ (s : ℕ) := if s < 5 then 78 else if s < 7 then 76 else 66

def intercept (s : ℕ) := if s < 5 then 6400 else if s < 7 then 6800 else 8800

def hurdle (i w n : ℕ) := w+n*n ≤ 400*levy i+(i-(n-1))*(i-(n-1))
instance (i w n : ℕ) : Decidable (hurdle i w n) := by unfold hurdle; infer_instance

private theorem interval : ∀ t : Fin 126,
    hurdle (101+t.val) 6400 78 ∧ hurdle (101+t.val) 6800 76 ∧
    hurdle (101+t.val) 8800 66 := by decide +kernel

theorem hurdles {i : ℕ} (hi : 101 ≤ i) (s : ℕ) : hurdle i (intercept s) (firstJ s) := by
  have h : hurdle i 6400 78 ∧ hurdle i 6800 76 ∧ hurdle i 8800 66 := by
    by_cases hh : i < 227
    · have he := interval ⟨i-101,by omega⟩
      simpa only [Fin.val_mk,Nat.add_sub_of_le hi] using he
    have h (n : ℕ) (hn : n ≤ 78) : 150*150 ≤ (i-(n-1))*(i-(n-1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have := h 78 (by decide)
    have := h 76 (by decide)
    have := h 66 (by decide)
    unfold hurdle
    omega
  unfold intercept firstJ
  split_ifs
  · exact h.1
  · exact h.2.1
  exact h.2.2

theorem first_possible {s j i k : ℕ} (h : (j,i,k) ∈ cells s true) : firstJ s ≤ j := by
  have h₁ := mem_filter.mp h
  have hi : 101 ≤ i := (mem_Ico.mp (mem_product.mp (mem_product.mp h₁.1).2).1).1
  have hk : levy i ≤ k := h₁.2.2.2 rfl
  have ht := (cap_nat s i j k).mp h₁.2.2.1
  have hu : riskUnits s j ≤ intercept s := min_le_left _ _
  have hh := hurdles hi s
  unfold hurdle at hh
  by_contra! hj
  have hg : i-(firstJ s-1) ≤ base i j := by unfold base; omega
  have he := Nat.mul_le_mul hg hg
  have hq := Nat.mul_le_mul (show j+1 ≤ firstJ s by omega) (show j+1 ≤ firstJ s by omega)
  omega

theorem q_floor {s j i k : ℕ} {q D V : ℝ} (h : (j,i,k) ∈ cells s true)
    (hb : TieBox i j k q D V) : node (firstJ s) ≤ q :=
  le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (first_possible h)) (by norm_num)) hb.qCell.1

theorem sharp (s : ℕ) : (firstJ s,101,30) ∈ cells s true := by
  simp only [cells,mem_filter,mem_product,mem_Ico,mem_range,accepted,firstJ,endJ,capped,startUnits,cutUnits]
  split_ifs <;> first | decide +kernel | omega

end Wits.Gaussian.V14.Geo.OuterTrial.FineGate
