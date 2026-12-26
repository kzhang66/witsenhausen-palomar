/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowContinuousH

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem speed_major [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) (v q : ℝ) :
    ∃ K, ∀ᶠ p : ℝ × ℝ in 𝓝 (t,v), (∀ j, left (C j) p.1 < right (C j) p.1) ∧
      ∀ z, ‖rowII C f p.2 q p.1 z‖ ≤ absorb K z ∧
        ‖valueII C f p.2 q p.1 z‖ ≤ absorb K z := by
  obtain ⟨M,hM,hh⟩ := velocity_local hf hp hs hc q
  let B := max M (|v+t*q|+1)
  have hv : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,v), |p.2+p.1*q| < |v+t*q|+1 :=
    (isOpen_lt (show Continuous (fun p : ℝ × ℝ => |p.2+p.1*q|) by fun_prop)
      continuous_const).eventually_mem (by change |v+t*q| < |v+t*q|+1;linarith)
  have hb : M ≤ B := le_max_left _ _
  have h₁ : 1 ≤ B := hM.trans hb
  have h₂ : 0 ≤ B := zero_le_one.trans h₁
  have h₃ := le_mul_of_one_le_left h₂ h₁
  refine ⟨B*(1+B),?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually hh,hv] with p ha hv'
  refine ⟨ha.1,?_⟩
  intro z
  have hu : |p.2+p.1*q| ≤ B := hv'.le.trans (le_max_right _ _)
  have he : |gap C f p.2 q p.1 z| ≤ B*(1+B) := by
    refine (abs_sub _ _).trans ?_
    rw [mul_add,mul_one]
    exact add_le_add hu (((ha.2 (p.2+z)).1.trans hb).trans h₃)
  have hd : |H C f (p.2+z) q p.1| ≤ B*(1+B)*(1+|z|) := by
    refine (ha.2 (p.2+z)).2.trans ?_
    have h₄ : |p.2+z+p.1*q| ≤ B+|z| := by
      rw [show p.2+z+p.1*q = p.2+p.1*q+z by ring]
      exact (abs_add_le _ _).trans (add_le_add hu le_rfl)
    refine (mul_le_mul hb (add_le_add le_rfl h₄) (by positivity) h₂).trans ?_
    rw [mul_assoc,←add_assoc,mul_add (1+B) 1,mul_one]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right h₂))) h₂
  have h₅ : 1 ≤ B*(1+B) := one_le_mul_of_one_le_of_one_le h₁ (le_add_of_nonneg_right h₂)
  have ht := (gaussian_bounds h₅ he hd).2.2
  refine ⟨by simpa only [norm_neg] using! ht.1,?_⟩
  have hw := ht.2
  rw [norm_mul,norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hw
  exact (le_mul_of_one_le_left (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans hw

end Wits.Gaussian.V13.Flow
