/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWDerivatives_T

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


def changeRate (θ y : ℝ) (i : Fin 13) (x : ℝ) :=
  velL θ i/phaseLength θ i - velX θ i x*pointW (phaseCut θ) i x/25 +
    velU θ i x*(y-cellSeries θ i x)
def scoreBound (y : ℝ) := 4+1.39*(|y|+45)

theorem source_derivative (x : ℝ) : HasDerivAt sourcePdf (-x/25*sourcePdf x) x := by
  unfold sourcePdf sourceShape
  convert (((((hasDerivAt_id' x).pow 2).div_const 50).neg).exp).const_mul (unitFactor/5) using 1
  norm_num
  ring

theorem change_limit (ht : |θ-pinned| ≤ 0.000000035) (hx : |x| ≤ 1) (i : Fin 13) (y : ℝ) :
    |changeRate θ y i x| < scoreBound y := by
  obtain ⟨h₁,h₂,h₃⟩ := velocity_limits ht hx i
  have hp := width_pos ht i
  have ha : |velL θ i| /phaseLength θ i < 1 := by
    rw [div_lt_iff₀ hp];linarith [(lengths ht i).1]
  have hb := mul_le_mul h₁.le (cell_radius ht (phase_point ht i hx)).le (abs_nonneg _)
    (by norm_num)
  have hc := mul_le_mul h₃.le ((abs_sub _ _).trans (add_le_add (le_refl |y|) (series_range ht i hx)))
    (abs_nonneg _) (by norm_num)
  rw [changeRate,scoreBound]
  refine (abs_add_le _ _).trans_lt ((add_le_add (abs_sub _ _) (le_refl _)).trans_lt ?_)
  rw [abs_div,abs_div,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<25),abs_mul,abs_mul]
  linarith

theorem continuous_change (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (x y : ℝ) :
    HasDerivAt (fun t => rowMass t y i x) (rowMass θ y i x*changeRate θ y i x) θ := by
  have hl := dl_phase θ i
  have hx := dx_phase θ i x
  have hu := du_phase θ i x
  have hf := (source_derivative _).comp θ hx
  have hg := (gauss_deriv _).comp θ (hu.const_sub y)
  have hh := ((hl.div_const 2).mul hf).mul hg
  have hp := width_pos ht i
  convert hh using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  simp only [Function.comp_apply,rowMass,sourceW,changeRate]
  change (phaseLength θ i/2*sourcePdf (pointW (phaseCut θ) i x)*gauss (y-cellSeries θ i x))*
     (velL θ i/phaseLength θ i-velX θ i x*pointW (phaseCut θ) i x/25+
      velU θ i x*(y-cellSeries θ i x)) = _
  field_simp
  ring

theorem sample_change (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) (y : ℝ) :
    HasDerivAt (fun t => singleDensity t y i j)
      (singleDensity θ y i j*changeRate θ y i (ruleNode j)) θ := by
  have hh := (continuous_change ht i (ruleNode j) y).const_mul (ruleCoeff j)
  have he {t : ℝ} (hp : 0 < phaseLength t i) :
      singleDensity t y i j = ruleCoeff j*rowMass t y i (ruleNode j) := by
    have hb : nodeSignal t i j = cellSeries t i (ruleNode j) := by
      rw [nodeSignal,nodePoint,realSignal,localZ,(point_identity t i _).1]
      congr 1;field_simp; ring
    rw [singleDensity,hb,nodeWeight,rowMass,sourceW]
    unfold nodePoint sourcePdf spanW phaseLength
    ring
  rw [he (width_pos ht i),mul_assoc]
  refine hh.congr_of_eventuallyEq ?_
  have hi : ∀ᶠ t in 𝓝 θ, 0 < phaseLength t i :=
    (dl_phase θ i).continuousAt.eventually (lt_mem_nhds (width_pos ht i))
  filter_upwards [hi] with t hp
  exact he hp

end Wits.Gaussian.V13.FixedPath
