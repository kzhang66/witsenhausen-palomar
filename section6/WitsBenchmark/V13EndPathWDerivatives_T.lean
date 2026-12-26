/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathWApplications
public import WitsBenchmark.V13EndPathWGaussian_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}


def velX (θ : ℝ) (i : Fin 13) (x : ℝ) := (nodeRate i θ x).re
def velL (θ : ℝ) (i : Fin 13) := (lengthRate i θ).re
def velU (θ : ℝ) (i : Fin 13) (x : ℝ) := (velocityDisk i θ x).re

theorem dx_phase (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => pointW (phaseCut t) i x) (velX θ i x) θ := by
  have hn := (disk_derivatives i θ x).2.2.1.real_of_complex
  have he (t : ℝ) : diskNode i t x = ((pointW (phaseCut t) i x:ℝ):ℂ) := by
    rw [diskNode,node_extension]
    simp only [pointW,complexNode,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div]
  simpa only [he,Complex.ofReal_re,velX] using hn

theorem dl_phase (θ : ℝ) (i : Fin 13) :
    HasDerivAt (fun t => phaseLength t i) (velL θ i) θ := by
  have hn := (disk_derivatives i θ 0).1.real_of_complex
  simpa only [diskLength,length_extension,Complex.ofReal_re,velL] using hn

theorem du_phase (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (fun t => cellSeries t i x) (velU θ i x) θ := by
  have hn := (signal_calculus i θ x).1.real_of_complex
  simpa only [profile_extension,Complex.ofReal_re,velU] using hn

theorem velocity_limits (ht : |θ-pinned| ≤ 0.000000035) (hx : |x| ≤ 1) (i : Fin 13) :
    |velX θ i x| < 1.34 ∧ |velL θ i| < 1.34 ∧ |velU θ i x| < 1.39 := by
  have hh := disk_real (ht.trans (by norm_num))
  exact ⟨(Complex.abs_re_le_norm _).trans_lt (node_real_bound (g:=phaseD θ)
    (fun j => (switch_control hh j).1) hx i),
    (Complex.abs_re_le_norm _).trans_lt (span_control hh i).1,
    (Complex.abs_re_le_norm _).trans_lt (analytic_velocity hh hx i).1⟩

theorem node_velocity (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    HasDerivAt (fun t => nodeSignal t i j) (velU θ i (ruleNode j)) θ := by
  refine (du_phase θ i (ruleNode j)).congr_of_eventuallyEq ?_
  have hi : ∀ᶠ t in 𝓝 θ, 0 < phaseLength t i :=
    (dl_phase θ i).continuousAt.eventually (lt_mem_nhds (width_pos ht i))
  filter_upwards [hi] with t hh
  rw [nodeSignal,nodePoint,realSignal,localZ,(point_identity t i _).1]
  congr 1
  field_simp; ring

end Wits.Gaussian.V13.FixedPath

