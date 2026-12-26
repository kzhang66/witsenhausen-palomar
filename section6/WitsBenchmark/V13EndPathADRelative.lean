/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADPosterior

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def phaseMult (y : ℝ) := 4+1.39*(|y|+45)
def phaseFitCap (y : ℝ) := 1.39+90*phaseMult y

theorem rateW_relative (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    |rateW θ i x| ≤ 4*argW θ i x := by
  have hl := wide_len ht i
  have ⟨hn,hv,hd,_⟩ := phase_sizes ht hx i
  have hr : |argL θ i/phaseLength θ i| ≤ 1 := by
    rw [abs_div,abs_of_pos hl,div_le_iff₀ hl]
    linarith only [hd,(length_full ht i).1]
  have he : rateW θ i x =
      (argL θ i/phaseLength θ i-argX θ i x/25*argV θ i x)*argW θ i x := by
    rw [rateW,argW_eq]
    field_simp
    ring
  rw [he,abs_mul,abs_of_pos (wide_mass ht i x).1]
  refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (wide_mass ht i x).1.le
  rw [abs_mul,abs_div (argX θ i x) 25,abs_of_pos (by norm_num : (0:ℝ)<25)]
  exact (add_le_add hr (mul_le_mul (div_le_div_of_nonneg_right hn (by norm_num))
    hv (abs_nonneg _) (by norm_num))).trans (by norm_num)

theorem rateP_relative (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) (y : ℝ) :
    |rateP θ y i x| ≤ phaseMult y * rowMass θ y i x := by
  obtain ⟨_,_,_,hu,hd,_⟩ := phase_sizes ht hx i
  have hp := wide_pos ht y i x
  have h₁ := mul_le_mul_of_nonneg_right (rateW_relative ht hx i)
    (bell_positive (y-cellSeries θ i x)).le
  rw [mul_assoc] at h₁
  change _ ≤ 4*rowMass θ y i x at h₁
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul ((abs_sub y _).trans (add_le_add (le_refl _) hu)) hd
      (abs_nonneg _) (by positivity)) hp.le
  rw [rateP]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (bell_positive _),phaseMult]
  linarith only [h₁,h₂]

end Wits.Gaussian.V13.FixedPath
