/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWMeasures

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

variable {h : ℝ → ℝ} {z w : ℂ} {R : ℝ}

def rootSource (t : Fin 14 → ℝ) (i : Fin 13) (z : ℂ) :=
  ((Real.sqrt (spanW t i/2*(unitFactor/5)) : ℝ):ℂ)*Complex.exp (-(complexNode t i z^2/100))

def analyticG (h : ℝ → ℝ) (θ : ℝ) (i : Fin 13) (z : ℂ) :=
  rootSource (phaseCut θ) i z*functionRow true h θ i z
def weightedG (h : ℝ → ℝ) (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  Real.sqrt (sourceW (phaseCut θ) i x)*rowG h θ i x

theorem root_squares {t : Fin 14 → ℝ} (hl : 0 < spanW t i) (z : ℂ) :
    rootSource t i z^2 = complexSource t i z := by
  have hp := norm_pos
  rw [rootSource,mul_pow,←Complex.ofReal_pow,Real.sq_sqrt (by positivity),pow_two,
    ←Complex.exp_add,complexSource]
  congr 2
  ring

theorem root_limit (ht : |θ-pinned| ≤ 0.000000035) (hz : ‖z‖ ≤ 3.5) (i : Fin 13) :
    ‖rootSource (phaseCut θ) i z‖ ≤ 8 := by
  have hh := (physical_disk (ht.trans (by norm_num)) i).bound z hz
  have hl : 0 < spanW (phaseCut θ) i := width_pos ht i
  rw [←root_squares hl,norm_pow] at hh
  nlinarith

theorem real_root {t : Fin 14 → ℝ} (hl : 0 < spanW t i) (x : ℝ) :
    rootSource t i x = ((Real.sqrt (sourceW t i x):ℝ):ℂ) := by
  have he : complexNode t i x = ((pointW t i x:ℝ):ℂ) := by
    simp only [pointW,complexNode,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div]
  let v := Real.sqrt (spanW t i/2*(unitFactor/5))*Real.exp (-(pointW t i x^2/100))
  have hv : rootSource t i x = (v:ℂ) := by
    rw [rootSource,he]
    unfold v
    push_cast
    rfl
  have hh := root_squares hl (x:ℂ)
  rw [hv,real_source,←Complex.ofReal_pow,Complex.ofReal_inj] at hh
  rw [hv,←hh,Real.sqrt_sq (by unfold v;positivity)]

theorem disk_G (ht : |θ-pinned| ≤ 0.000000035) (hm : Measurable h)
    (hh : ∀ y, |h y| ≤ 45) (i : Fin 13) :
    DiskBound (weightedG h θ i) (analyticG h θ i) 1000000 where
  diff := by
    have hr : Differentiable ℂ (rootSource (phaseCut θ) i) := by
      unfold rootSource complexNode;fun_prop
    exact (hr.mul (function_row_diff true hm hh θ i)).differentiableOn
  bound := by
    intro z hz
    have hb : ‖functionRow true h θ i z‖ < 10^5 := complex_row_limit ht hh hz i true
    rw [analyticG,norm_mul]
    exact (mul_le_mul (root_limit ht hz i) hb.le (norm_nonneg _) (by norm_num)).trans (by norm_num)
  agrees := by
    intro x _
    have hl : 0 < spanW (phaseCut θ) i := width_pos ht i
    rw [analyticG,real_root hl,real_G,←Complex.ofReal_mul,Complex.ofReal_re]
    rfl

theorem weighted_error45 (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13)
    (hx : |x| ≤ 1.00061) :
    |weightedG (fitted0 θ) θ i x-truncW (analyticG (fitted0 θ) θ i) 46 x| < 1.4/10^19 :=
  error45 (disk_G ht (measurable_fit θ) (fitted_range ht) i) hx

end Wits.Gaussian.V13.FixedPath
