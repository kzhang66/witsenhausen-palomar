/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABStability

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def sweep (r : ℝ) := pinned+0.000000035*r
def unscale (θ : ℝ) := (θ-pinned)/0.000000035
def centerRow (g : ℝ → ℝ) (x : ℝ) := g (pinned+(0.004/3.5)*x)
def PhaseDisk (g : ℝ → ℝ) := ∃ F, DiskBound (centerRow g) F (10^8)
def amplitude7 (p : Fin 7 → ℝ) := (∑ j, |p j|)+4/10^20
def phaseSamples (g : ℝ → ℤ) (j : Fin 7) := val430 (g (sweep (sample7 j)))
def phaseCap (g : ℝ → ℤ) := amplitude7 (solve7 (phaseSamples g))

theorem sweep_center (g : ℝ → ℝ) : fineRow (centerRow g) = fun r => g (sweep r) := by
  funext r
  rw [fineRow,centerRow,sweep,phaseZoom]
  congr 1
  ring

theorem sweep_range (hr : |r| ≤ 1) : |sweep r-pinned| ≤ 0.000000035 := by
  rw [sweep,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.000000035)]
  exact mul_le_of_le_one_right (by norm_num) hr

theorem sweep_back (ht : |θ-pinned| ≤ 0.000000035) :
    |unscale θ| ≤ 1 ∧ sweep (unscale θ) = θ := by
  rw [unscale,abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.000000035),div_le_one (by norm_num),sweep]
  exact ⟨ht,by ring⟩

theorem phaseCap_pos (g : ℝ → ℤ) : 0 ≤ phaseCap g := by
  unfold phaseCap amplitude7
  positivity

theorem cap_valid {g : ℝ → ℝ} {w : ℝ → ℤ}
    (h : PhaseDisk g) (ha : ∀ θ, |θ-pinned| ≤ 0.000000035 → |val430 (w θ)-g θ| < 1/10^24)
    (ht : |θ-pinned| ≤ 0.000000035) : |g θ| ≤ phaseCap w := by
  obtain ⟨F,hF⟩ := h
  have hy : sampleError7 (centerRow g) (phaseSamples w) (1/10^24) := by
    intro j
    rw [sweep_center]
    exact (ha _ (sweep_range (sample_radius j))).le
  obtain ⟨hr,he⟩ := sweep_back ht
  have he' := row_allowance hF hy hr
  simp only [sweep_center,he] at he'
  have hh : |poly7 (solve7 (phaseSamples w)) (unscale θ)| ≤ ∑ j, |solve7 (phaseSamples w) j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hr)
  unfold phaseCap amplitude7
  linarith only [he',hh,abs_sub_abs_le_abs_sub (g θ)
    (poly7 (solve7 (phaseSamples w)) (unscale θ))]

end Wits.Gaussian.V13.FixedPath
