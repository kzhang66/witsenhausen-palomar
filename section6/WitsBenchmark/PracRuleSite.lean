/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleCursor

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def sitePrice (m U j : ℤ) : ℤ :=
  if j ≤ lowerSite U then
    let n := (lowerSite U-j).toNat
    if n < 18720 then (cursor m (lowerGap U) n).1 else 0
  else
    let n := (j-(lowerSite U+1)).toNat
    if n < 18720 then (cursor m (upperGap U) n).1 else 0

theorem at_left (m U : ℤ) (n : ℕ) (hn : n < 18720) :
    sitePrice m U (lowerSite U-n) = (cursor m (lowerGap U) n).1 := by
  unfold sitePrice
  rw [if_pos (by omega)]
  simp [hn]

theorem at_right (m U : ℤ) (n : ℕ) (hn : n < 18720) :
    sitePrice m U (lowerSite U+1+n) = (cursor m (upperGap U) n).1 := by
  unfold sitePrice
  rw [if_neg (by omega)]
  simp [hn]

theorem site_cases (m U j : ℤ) :
    sitePrice m U j = 0 ∨
      (∃ n : ℕ, n < 18720 ∧ j = lowerSite U-n) ∨
      (∃ n : ℕ, n < 18720 ∧ j = lowerSite U+1+n) := by
  by_cases hj : j ≤ lowerSite U
  · by_cases hn : (lowerSite U-j).toNat < 18720
    · exact Or.inr (Or.inl ⟨_,hn,by omega⟩)
    exact Or.inl (by simp [sitePrice,hj,hn])
  by_cases hn : (j-(lowerSite U+1)).toNat < 18720
  · exact Or.inr (Or.inr ⟨_,hn,by omega⟩)
  exact Or.inl (by simp [sitePrice,hj,hn])

theorem allowed_sites (U : ℤ) (hu : |cents U| ≤ 65) (n : ℕ) (hn : n ≤ 18720) :
    lowerSite U-n ∈ grid86 ∧ lowerSite U+1+n ∈ grid86 := by
  have hk : -67600 ≤ lowerSite U ∧ lowerSite U ≤ 67600 := by
    rw [lower_index]
    have hlo : (-(67600:ℤ):ℤ) ≤ ⌊1040*cents U⌋ := Int.le_floor.mpr (by
      push_cast;linarith only [(abs_le.mp hu).1])
    have hhi : ⌊1040*cents U⌋ < (67601:ℤ) := Int.floor_lt.mpr (by
      push_cast;linarith only [(abs_le.mp hu).2])
    omega
  simp only [grid86,Finset.mem_Icc]
  omega

theorem site_support (m U : ℤ) (hu : |cents U| ≤ 65) (j : ℤ) (hj : j ∉ grid86) :
    sitePrice m U j = 0 := by
  rcases site_cases m U j with h|⟨n,hn,rfl⟩|⟨n,hn,rfl⟩
  · exact h
  · exact (hj (allowed_sites U hu n hn.le).1).elim
  exact (hj (allowed_sites U hu n hn.le).2).elim

end Wits.Gaussian.Reference.Rule
