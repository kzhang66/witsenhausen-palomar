/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRoundedDD

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

variable {i j : ℤ}

theorem within_steps (hi : |site i-a| < 0.04) (j : ℤ) :
    |site j-a| < 0.04*((↑|j-i|:ℝ)+1) := by
  have hh := abs_sub_le (site j) (site i) a
  have he : |site j-site i| = 0.04*(↑|j-i|:ℝ) := by
    rw [site,site,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 0.04),
      Int.cast_abs,Int.cast_sub]
  linarith only [hh,he,hi]

theorem near89 (hi : |site i-a| < 0.04) (hj : |j-i| ≤ 89) : |site j-a| < 3.60 := by
  have hv : (↑|j-i|:ℝ) ≤ 89 := by exact_mod_cast hj
  linarith only [within_steps hi j,hv]

theorem near99 (hi : |site i-a| < 0.04) (hj : |j-i| ≤ 99) : |site j-a| < 4 := by
  have hv : (↑|j-i|:ℝ) ≤ 99 := by exact_mod_cast hj
  linarith only [within_steps hi j,hv]

def Facing (h : ℝ → ℝ) (a x w : ℝ) : Prop :=
  (a ≤ x ∧ w = rightPart h a) ∨ (x ≤ a ∧ w = leftPart h a)

def extra (s : ℝ) := min 0.10 (0.04*(5.2-s)^2)

theorem guard_payment (hG : R h a < 0.16) (hf : Facing h a x w) (hw : w < 0.0145)
    (hs : |x-a| ≤ s) (hs' : s ≤ 4) :
    0.35 + extra s ≤ restraint h a x := by
  rw [restraint,if_pos]
  · have hu := pow_le_pow_left₀ (show 0 ≤ 5.2-s by linarith only [hs'])
      (sub_le_sub_left hs 5.2) 2
    unfold extra
    exact le_min (by linarith only [min_le_left (0.10:ℝ) (0.04*(5.2-s)^2)])
      (add_le_add le_rfl ((min_le_right _ _).trans (by linarith only [hu])))
  refine ⟨hG,hs.trans hs',?_⟩
  rcases hf with ⟨ha,rfl⟩|⟨ha,rfl⟩
  · exact .inl ⟨ha,hw⟩
  exact .inr ⟨ha,hw⟩

theorem mixed_full (hG : R h a < 0.16) (hf : Facing h a (site j) w)
    (hi : |site i-a| < 0.04) (hj : |j-i| ≤ 89) (hw : w < 0.0145) (z : ℝ) :
    spare h a z (site j) = 0.45 := by
  have hh := guard_payment hG hf hw (near89 hi hj).le (by norm_num)
  norm_num [extra] at hh
  apply le_antisymm (spare_bounds _ _ _ _).2
  rw [spare]
  split
  · exact le_rfl
  apply le_max_of_le_left
  linarith

theorem long_payment (hG : R h a < 0.16) (hf : Facing h a (site j) w)
    (hi : |site i-a| < 0.04) (hj : |j-i| ≤ 99) (hw : w < 0.0145) :
    0.35 + extra (0.04*((↑|j-i|:ℝ)+1)) ≤ restraint h a (site j) := by
  have hv : (↑|j-i|:ℝ) ≤ 99 := by exact_mod_cast hj
  exact guard_payment hG hf hw (within_steps hi j).le (by linarith only [hv])

end Wits.Gaussian.Local.Sites
