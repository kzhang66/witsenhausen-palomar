/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixHinge
public import WitsBenchmark.V14BridgeMatrixMirror_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
namespace Signal
variable {w : Window} {v M l : ℝ}
structure Allowed (w : Window) (v M : ℝ) : Prop where
  zone : MeasurableSet w.zone
  den : Measurable w.density
  mean : Measurable w.upper
  pos : ∀ y ∈ w.zone, 0 < w.density y
  span : ∀ y ∈ w.zone, max 0 (v-w.upper y) ≤ M
  size : 0 ≤ M

def slope (w : Window) (l v : ℝ) (y : ℝ) :=
  pointSlope (w.density y) l v (w.upper y) y

theorem slope_cap (hw : Allowed w v M) (hl : 0 ≤ l) {y : ℝ} (hy : y ∈ w.zone) :
    |slope w l v y| ≤ M^2 * envelope v y + 2*M*φ v y := by
  have hm := hw.span y hy
  have hd : 0 ≤ max 0 (v-w.upper y) := le_max_left _ _
  have hp := phi_pos v y
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := fraction hp hp (hw.pos y hy) hl
  have ha := (mul_le_of_le_one_left (mul_nonneg (abs_nonneg (y-v)) hp.le) h₄).trans
    (envelope_abs v y)
  have hb := mul_le_mul ha (pow_le_pow_left₀ hd hm 2) (sq_nonneg _)
    ((mul_nonneg (abs_nonneg _) hp.le).trans (envelope_abs v y))
  unfold slope pointSlope
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ ?_
  · rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg h₃,abs_of_pos hp,abs_of_nonneg (sq_nonneg (max 0 (v-w.upper y))),
        mul_comm (M^2)]
    exact hb
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) h₁) hd)]
  linarith only [mul_le_mul h₂ hm hd hp.le]

theorem smooth_integrals (hw : Allowed w v M) (hl : 0 ≤ l) :
    IntegrableOn (proxy true w.density w.upper l v) w.zone ∧
    IntegrableOn (slope w l v) w.zone := by
  have h₁ := hw.den
  have h₂ := hw.mean
  constructor
  · have hm : Measurable (proxy true w.density w.upper l v) := by
      unfold proxy signed φ gaussianPDFReal
      simp only [if_true]
      fun_prop
    apply ((one_gain v).1.mul_const (M^2)).integrableOn.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hw.zone] with y hy
    obtain ⟨hh,hp,_⟩ := fraction (phi_pos v y) (phi_pos v y) (hw.pos y hy) hl
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ proxy true w.density w.upper l v y from
      mul_nonneg hh (sq_nonneg _))]
    exact mul_le_mul hp (pow_le_pow_left₀ (le_max_left _ _) (hw.span y hy) 2) (sq_nonneg _) (phi_pos ..).le
  have hm : Measurable (slope w l v) := by
    unfold slope pointSlope rate tangent φ gaussianPDFReal
    fun_prop
  apply (((average v).1.const_mul (M^2)).add ((one_gain v).1.const_mul (2*M))).integrableOn.mono'
    hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem hw.zone] with y hy
  rw [Real.norm_eq_abs]
  exact slope_cap hw hl hy
end Signal
end Wits.Gaussian.V14.RayProof
