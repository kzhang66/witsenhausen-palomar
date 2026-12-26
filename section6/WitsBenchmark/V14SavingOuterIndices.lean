/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP45Trace_M

@[expose] public section

open Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 3200000
variable {p : Parameters} {m L β ξ c y w : ℝ} {s i j k : ℕ} {next : Bool}

/-- Exact integer thresholds for v14, lines 4453–4457. The slope at
    the upper endpoint 3 is 0.18. Do not shift this boundary to j = 120. -/
def firstOK (i j k : ℕ) : Prop :=
  8400+(if j < 120 then 9 else 10)*(j+1) < 50*i ∧ 92 < j ∧
    j+76 ≤ i ∧ i < j+234 ∧ k < 27

def lengthMilli (s i : ℕ) : ℕ :=
  if 10*s+i ≤ 400 then 4780 else if 10*s+i ≤ 640 then 5100
  else if 10*s+i ≤ 960 then 5650 else 6100

def secondOK (s i j k : ℕ) : Prop :=
  k < 22 ∧ (i < j+100 → 50*s+5*i < 2838) ∧ 27*(i+1) < 27*j+lengthMilli s i

instance (i j k : ℕ) : Decidable (firstOK i j k) := by unfold firstOK; infer_instance
instance (s i j k : ℕ) : Decidable (secondOK s i j k) := by unfold secondOK; infer_instance

theorem first_exact (i j k : ℕ) : firstOK i j k ↔ TestOne i j k := by
  have h₀ : node j+0.025 ≤ 3 ↔ j < 120 := by
    rw [show j < 120 ↔ j ≤ 119 by omega]
    have he : j ≤ 119 ↔ (j:ℝ) ≤ 119 := by norm_cast
    rw [he,node]
    constructor <;> intro h <;> linarith only [h]
  have hg : 8400+(if j < 120 then 9 else 10)*(j+1) < 50*i ↔ 4.2 < gapFloor i j := by
    unfold gapFloor slopeEdge Saving.Near.rate
    simp only [h₀]
    by_cases hj : j < 120
    · rw [if_pos hj,if_pos hj]
      have he : 8400+9*(j+1) < 50*i ↔ 8400+9*((j:ℝ)+1) < 50*i := by norm_cast
      rw [he,node,node]
      constructor <;> intro h <;> linarith only [h]
    rw [if_neg hj,if_neg hj]
    have he : 8400+10*(j+1) < 50*i ↔ 8400+10*((j:ℝ)+1) < 50*i := by norm_cast
    rw [he,node,node]
    constructor <;> intro h <;> linarith only [h]
  unfold firstOK TestOne
  rw [hg,show 92 < j ↔ 92 < (j:ℝ) by norm_cast,
    show j+76 ≤ i ↔ (j:ℝ)+76 ≤ i by norm_cast,
    show i < j+234 ↔ (i:ℝ) < (j:ℝ)+234 by norm_cast,
    show k < 27 ↔ (k:ℝ) < 27 by norm_cast]
  unfold floorD floorV node
  refine and_congr_right fun _ => ?_
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)) <;>
    constructor <;> intro h <;> linarith only [h]

theorem length_exact (s i j : ℕ) :
    (lengthMilli s i:ℝ) = 1000*maxLength (centerLo s + node j + floorD i j) := by
  have h (n : ℕ) : 10*s+i ≤ n ↔ 10*(s:ℝ)+i ≤ n := by norm_cast
  have h₁ : 10*s+i ≤ 400 ↔ centerLo s+node j+floorD i j ≤ 20 := by
    rw [h]
    unfold centerLo floorD node
    norm_num
    constructor <;> intro e <;> linarith only [e]
  have h₂ : 10*s+i ≤ 640 ↔ centerLo s+node j+floorD i j ≤ 26 := by
    rw [h]
    unfold centerLo floorD node
    norm_num
    constructor <;> intro e <;> linarith only [e]
  have h₃ : 10*s+i ≤ 960 ↔ centerLo s+node j+floorD i j ≤ 34 := by
    rw [h]
    unfold centerLo floorD node
    norm_num
    constructor <;> intro e <;> linarith only [e]
  unfold lengthMilli maxLength
  simp only [h₁,h₂,h₃]
  split_ifs <;> norm_num

theorem second_exact (s i j k : ℕ) : secondOK s i j k ↔ TestTwo s i j k := by
  have h₁ : k < 22 ↔ floorV k < 0.22 ∧ floorV k < 0.24 := by
    rw [show k < 22 ↔ (k:ℝ) < 22 by norm_cast]
    unfold floorV
    exact ⟨fun h => ⟨by linarith,by linarith⟩,fun h => by linarith only [h.1]⟩
  have h₂ : i < j+100 ↔ floorD i j < 2.5 := by
    rw [show i < j+100 ↔ (i:ℝ) < (j:ℝ)+100 by norm_cast]
    unfold floorD node
    constructor <;> intro h <;> linarith only [h]
  have h₃ : 50*s+5*i < 2838 ↔ centerLo s+node j+floorD i j+0.81 < 25 := by
    rw [show 50*s+5*i < 2838 ↔ 50*(s:ℝ)+5*i < 2838 by norm_cast]
    unfold centerLo floorD node
    constructor <;> intro h <;> linarith only [h]
  have h₄ : 27*(i+1) < 27*j+lengthMilli s i ↔
      1.08*(floorD i j+0.025) < maxLength (centerLo s+node j+floorD i j) := by
    rw [show 27*(i+1) < 27*j+lengthMilli s i ↔
      27*((i:ℝ)+1) < 27*(j:ℝ)+lengthMilli s i by norm_cast,length_exact s i j]
    unfold floorD node
    constructor <;> intro h <;> linarith only [h]
  unfold secondOK TestTwo
  rw [h₁,h₂,h₃,h₄,and_assoc]

/-- Reduce the remaining tests to the exact bad indices. A certificate
    provider must refute the numerical constraints, without access to T. -/
def Refute (p : Parameters) (next : Bool) : Prop :=
  ∀ (s i j k : ℕ) (m L β ξ c : ℝ), RowCode s m L β ξ c →
    s < 124 → 101 ≤ i → i < 480 → 48 ≤ j → j ≤ 229 → k < 160 →
    (s < 60 → j < 218) → priceGate i j k →
    (if next then firstOK i j k ∧ ¬ secondOK s i j k else ¬ firstOK i j k) →
    ∀ y w, ¬ Necessary p next s i j k m L β ξ c y w

theorem sweep_of_refute (h : Refute p next) : Sweep p next := by
  intro s i j k m L β ξ c y w hrow hn hp
  obtain ⟨hs,hi,_,hj,hj',hk⟩ := hn.indices
  have he : s < 60 → j < 218 := by
    intro hx
    have ht := hn.early hx
    unfold node at ht
    exact_mod_cast (show (j:ℝ)<218 by linarith only [ht])
  by_contra hb
  apply h _ _ _ _ _ _ _ _ _ hrow hs hi hn.gate.1 hj hj' hk he hn.gate _ y w hn
  cases next
  · exact fun hf => hb ((first_exact i j k).mp hf)
  exact ⟨(first_exact i j k).mpr (hp rfl),fun hg => hb ((second_exact s i j k).mp hg)⟩

end Wits.Gaussian.V14.Geo.OuterTrial
