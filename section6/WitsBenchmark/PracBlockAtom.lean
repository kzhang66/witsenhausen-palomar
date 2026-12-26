/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBlockSeed
public import WitsBenchmark.PracBlockRoute
public import WitsBenchmark.PracBlockColumn

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule.Block
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1600
variable {a b c d e i j k m n p q r t u v w x y z : ℕ} {dir : Bool}

variable {X M U : ℤ}

theorem head_eq (X M U : ℤ) :
    headAt (X,U,M) = ((lowerSite U+87361).toNat,(U+offset).toNat,
       couple (initialR M (lowerGap U)),couple (initialR M (upperGap U))) := rfl

theorem admissible_head (X : ℤ) (hm : 0 ≤ cents M) (hm' : cents M ≤ 1)
    (hu : |cents U| ≤ 65) :
    Good (headAt (X,U,M)) ∧ (headAt (X,U,M)).1 ≤ 174720 := by
  rw [head_eq]
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := bracket U
  refine ⟨⟨(offset_limits hu).2,clean_seed hm hm' ha hb,clean_seed hm hm' hc hd⟩,?_⟩
  have hh := site_limits hu
  dsimp only
  omega

theorem at_site (X : ℤ) (hm : 0 ≤ cents M) (hm' : cents M ≤ 1)
    (hu : |cents U| ≤ 65) (j : ℕ) :
    (atCol (headAt (X,U,M)) j:ℤ) = sitePrice M U (j-87360) := by
  have hh := site_limits hu
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := bracket U
  rw [atCol,head_eq,sitePrice]
  dsimp only
  by_cases hj : (j:ℤ)-87360 ≤ lowerSite U
  · rw [if_pos hj,if_pos (by omega),walk_weight hm hm' ha hb]
    rw [show (lowerSite U+87361).toNat-1-j=(lowerSite U-(j-87360)).toNat by omega]
  rw [if_neg hj,if_neg (by omega),walk_weight hm hm' hc hd]
  rw [show j-(lowerSite U+87361).toNat=(j-87360-(lowerSite U+1)).toNat by omega]

theorem site_end (M : ℤ) (hu : |cents U| ≤ 65) : sitePrice M U 87360 = 0 := by
  have hh := site_limits hu
  rcases site_cases M U 87360 with h|⟨n,hn,he⟩|⟨n,hn,he⟩ <;> omega

end Wits.Gaussian.Reference.Rule.Block
