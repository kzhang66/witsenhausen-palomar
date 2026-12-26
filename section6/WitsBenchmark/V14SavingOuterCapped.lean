/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterIndices

@[expose] public section

open Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 2600000
variable {p : Parameters} {next : Bool} {s i j k : ℕ}

def startUnits (s : ℕ) : ℤ :=
  if s < 5 then 6400 else if s < 7 then 6800 else 8800

def cutUnits (s j : ℕ) : ℤ :=
  if s < 60 then
    if 198 ≤ j then 6400 else if 182 ≤ j then 8000 else 8800
  else 8800

def capped (s i j k : ℕ) : Prop :=
  let z := (i:ℤ)-j
  400*(k:ℤ) + (if 0 ≤ z then z^2 else (z+1)^2) <
    min (startUnits s) (cutUnits s j) + ((j:ℤ)+1)^2

theorem cap_units (s j : ℕ) :
    ((min (startUnits s) (cutUnits s j) : ℤ) : ℝ) = 40000*capRisk s j := by
  have h₁ : centerHi s ≤ 11.25 ↔ s < 5 := by
    unfold centerHi centerLo
    rw [show s < 5 ↔ (s:ℝ) ≤ 4 by norm_cast; omega]
    constructor <;> intro h <;> linarith
  have h₂ : centerHi s ≤ 11.75 ↔ s < 7 := by
    unfold centerHi centerLo
    rw [show s < 7 ↔ (s:ℝ) ≤ 6 by norm_cast; omega]
    constructor <;> intro h <;> linarith
  have h₃ : 4.95 ≤ node j ↔ 198 ≤ j := by
    unfold node
    rw [show 198 ≤ j ↔ 198 ≤ (j:ℝ) by norm_cast]
    constructor <;> intro h <;> linarith
  have h₄ : 4.55 ≤ node j ↔ 182 ≤ j := by
    unfold node
    rw [show 182 ≤ j ↔ 182 ≤ (j:ℝ) by norm_cast]
    constructor <;> intro h <;> linarith
  have h₅ : (startUnits s : ℝ) = 40000*firstCap s := by
    simp only [firstCap,startUnits,h₁,h₂]
    split_ifs <;> norm_num
  have h₆ : (cutUnits s j : ℝ) = 40000*cutCap s j := by
    simp only [cutCap,cutUnits,h₃,h₄]
    split_ifs <;> norm_num
  rw [Int.cast_min, h₅,h₆,capRisk]
  rcases le_total (firstCap s) (cutCap s j) with h|h
  · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 40000))]
  rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 40000))]

theorem capped_exact (s i j k : ℕ) : capped s i j k ↔
    floorV k + minEffort i j < capRisk s j + 0.04*(node j+0.025)^2 := by
  have h := cap_units s j
  unfold capped floorV minEffort floorD node
  dsimp only
  by_cases he : 0 ≤ (i:ℤ)-j
  · rw [if_pos he]
    have he' : 0 ≤ (i:ℝ)-j := by exact_mod_cast he
    rw [max_eq_left (show -(↑i / 40 - ↑j / 40) - 0.025 ≤ ↑i / 40 - (j:ℝ) / 40 by linarith only [he']),max_eq_left (by linarith only [he'])]
    rw [← Int.cast_lt (R := ℝ), Int.cast_add, Int.cast_add, h]
    push_cast
    constructor <;> intro ha <;> linarith only [ha]
  rw [if_neg he]
  have he' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
  rw [max_eq_right (show (i:ℝ) / 40 - ↑j / 40 ≤ -(↑i / 40 - ↑j / 40) - 0.025 by linarith only [he']),max_eq_left (by linarith only [he'])]
  rw [← Int.cast_lt (R := ℝ), Int.cast_add, Int.cast_add, h]
  push_cast
  constructor <;> intro ha <;> linarith only [ha]

def CappedRefute (p : Parameters) (next : Bool) : Prop :=
  ∀ (s i j k : ℕ) (m L β ξ c : ℝ), RowCode s m L β ξ c →
    s < 124 → 101 ≤ i → i < 480 → 48 ≤ j → j ≤ 229 → k < 160 →
    (s < 60 → j < 218) → priceGate i j k → capped s i j k →
    (if next then firstOK i j k ∧ ¬ secondOK s i j k else ¬ firstOK i j k) →
    ∀ y w, ¬ Necessary p next s i j k m L β ξ c y w

theorem capped_refute (h : CappedRefute p next) : Refute p next := by
  intro s i j k m L β ξ c hr hs hi hu hj hj' hk he hg hb y w hn
  exact h s i j k m L β ξ c hr hs hi hu hj hj' hk he hg
    ((capped_exact s i j k).mpr hn.upper) hb y w hn

end Wits.Gaussian.V14.Geo.OuterTrial
