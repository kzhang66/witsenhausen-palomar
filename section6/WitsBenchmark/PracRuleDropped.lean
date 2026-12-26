/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleScale
public import WitsBenchmark.PracRulePacked

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {ι : Type} [Fintype ι] {m u : ι → ℝ} {z : ℂ}
variable {w v : ι → ℝ}
variable {V : ℤ → ι → ℝ} {s : Finset ℤ}

structure Retained (m u : ι → ℝ) (V : ℤ → ι → ℝ) (s : Finset ℤ) : Prop where
  nn : ∀ j i, 0 ≤ V j i
  le : ∀ j i, V j i ≤ vector m u (j/1040) i
  off : ∀ j ∉ s, ∀ i, V j i = 0

def vMass (V : ℤ → ι → ℝ) (j : ℤ) := ∑ i, V j i
def vCost (V : ℤ → ι → ℝ) (u : ι → ℝ) (j : ℤ) := fitCost (V j) u

theorem v_vanish (h : Retained m u V s) {j : ℤ} (hj : j ∉ s) :
    vMass V j = 0 ∧ vCost V u j = 0 := by
  simp [vMass,vCost,fitCost,mom,h.off j hj]

theorem column_gap (hc : Cloud m u) (h : Retained m u V s) (j : ℤ) :
    0 ≤ pointPrice m u (j/1040) - vCost V u j ∧
    pointPrice m u (j/1040) - vCost V u j ≤
      132^2*(pointDensity m u (j/1040) - vMass V j) := by
  rw [pointDensity,zeroth]
  exact fit_gap (h.nn j) (h.le j) hc.signal

theorem dropped_bound (hc : Cloud m u) (h : Retained m u V s) :
    0 ≤ trap (pointPrice m u) - (∑ j ∈ s, vCost V u j)/1040 ∧
    trap (pointPrice m u) - (∑ j ∈ s, vCost V u j)/1040 ≤
    132^2*(trap (pointDensity m u) - (∑ j ∈ s, vMass V j)/1040) := by
  have hm (j) (hj : j ∉ s) : vMass V j = 0 := (v_vanish h hj).1
  have hv (j) (hj : j ∉ s) : vCost V u j = 0 := (v_vanish h hj).2
  obtain ⟨hl,hr⟩ := price_sums hc
  have ha := summable_of_ne_finset_zero (L := .unconditional _) hm
  have hb := summable_of_ne_finset_zero (L := .unconditional _) hv
  rw [trap,trap,← tsum_eq_sum (L := .unconditional _) hm,← tsum_eq_sum (L := .unconditional _) hv,← sub_div,← sub_div,
      ← hr.tsum_sub hb,← hl.tsum_sub ha,← mul_div_assoc,← tsum_mul_left]
  exact ⟨div_nonneg (tsum_nonneg fun j => (column_gap hc h j).1) (by norm_num),
    div_le_div_of_nonneg_right
      ((hr.sub hb).tsum_le_tsum (fun j => (column_gap hc h j).2) ((hl.sub ha).mul_left _))
      (by norm_num)⟩

theorem restored_bound (hc : Cloud m u) (h : Retained m u V s)
    (hl : (∑ i, m i) - (∑ j ∈ s, vMass V j)/1040 + 1/10^40 < 2/10^40) :
    |(∑ j ∈ s, vCost V u j)/1040 - fittedNoise m u| < 4/10^36 := by
  obtain ⟨h1,h2⟩ := trap_cost hc
  obtain ⟨h3,h4⟩ := dropped_bound hc h
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith only [h1.2,h2.1,h2.2,h3,h4,hl]

end Wits.Gaussian.Reference.Rule
