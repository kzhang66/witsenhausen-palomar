/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterIntegralArith

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13
namespace Rows
def unitsH : ℕ := 10^24
def tested (l r m n : ℕ) : Prop :=
  m*1000000 + minusH l 220 + 220 ≤ plusH l 220 ∧
  plusH r 221 + 221 ≤ n*1000000 + minusH r 221

def boundedH (x : ℝ) (m n : ℕ) : Prop :=
  (m:ℝ) ≤ (unitsH:ℝ)*Harea x ∧ (unitsH:ℝ)*Harea x ≤ n

theorem units_positive : 0 < (unitsH:ℝ) := by norm_num [unitsH]

theorem bracketing {l r m n : ℕ} (h : tested l r m n) {x : ℝ}
    (hl : valH l ≤ x) (hr : x ≤ valH r) : boundedH x m n := by
  have hn (q) : 0 ≤ valH q := by unfold valH;positivity
  have hp : (scaleH:ℝ) = (unitsH:ℝ)*1000000 := by norm_num [scaleH,unitsH]
  have hu := units_positive
  have e₁ : (m:ℝ)*1000000 + (minusH l 220:ℝ) + 220 ≤ (plusH l 220:ℝ) := by
    exact_mod_cast h.1
  have e₂ : (plusH r 221:ℝ) + 221 ≤ (n:ℝ)*1000000 + (minusH r 221:ℝ) := by
    exact_mod_cast h.2
  have h₁ := (abs_le.mp (sum_enclosure l 220)).1
  have h₂ := (abs_le.mp (sum_enclosure r 221)).2
  rw [hp] at h₁ h₂
  norm_num only [Nat.cast_ofNat] at h₁ h₂
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((area_sandwich (hn l)).1.trans (area_mono hl)) hu.le)
    linarith only [e₁,h₁]
  · refine le_trans (mul_le_mul_of_nonneg_left
      ((area_mono hr).trans (area_sandwich (hn r)).2) hu.le) ?_
    linarith only [e₂,h₂]


end Rows

end Wits.Gaussian.V14.Outer
