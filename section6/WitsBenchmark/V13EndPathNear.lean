/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathRelDensity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ν : Measure Ω} [IsFiniteMeasure ν] {N c d : ℝ}

def DensityBounds (μ ν : Measure Ω) (U V : Ω → ℝ) (a c : ℝ) : Prop :=
  ∀ x, |x| ≤ 2.15 → 0 ≤ excess μ ν U V a c x ∧ excess μ ν U V a c x ≤ threshold |x|/6.16

theorem from_table (h : Data μ U V M) (h' : Data ν U V N) (hc : smallCell ν U V a)
    (he : DensityBounds μ ν U V a c) (d : ℝ) :
    LocalRatio (fun x => w μ U V a (c-d) (c+d) (c+x)) (multiplier ν U V a c d)
      (post ν U V a c-c) := by
  have hK : 0 < multiplier ν U V a c d :=
    div_pos (pow_pos (mul_pos norm_pos (Real.exp_pos _)) 2) (mass_pos h' _ _)
  refine ⟨hK,?_⟩
  intro x hx
  have ht := tilt_bounds h' hc c x
  have hl := he x hx
  simp only [proportional h h',narrow,sq_abs]
  rw [show -0.66^2*x^2/8 = -(0.66^2*x^2/8) by ring,Real.exp_neg (0.66^2*x^2/8)]
  exact scalar_ratio hK (Real.exp_pos _) (Real.exp_pos _) ht.1 ht.2
    (le_add_of_nonneg_right hl.1) (add_le_add_right hl.2 1)

theorem same_sign (h : Data μ U V M) (h' : Data ν U V N) (hc : smallCell ν U V a)
    (u v : ℝ) (hd : |v-u| ≤ 0.66) (he : DensityBounds μ ν U V a ((u+v)/2)) :
    0 < ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  let c := (u+v)/2
  let d := (v-u)/2
  have hu : u = c-d := by unfold c d;ring
  have hv : v = c+d := by unfold c d;ring
  have ha : |d| ≤ 0.33 := by
    rw [abs_le] at hd ⊢
    unfold d;constructor <;> linarith
  have hh := from_table h h' hc he d
  change LocalRatio (fun x => w μ U V a (c-d) (c+d) (c+x)) _ _ at hh
  rw [←hu,←hv] at hh
  exact close_pair h a u v c d hu hv ha hh

theorem different_sign (h : Data μ U V M) (a u v : ℝ) (hl : 5.5 ≤ |v-u|)
    (hu : endpoint (post μ U V a) u) (hv : endpoint (post μ U V a) v) :
    0 ≤ ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  rcases le_total u v with hf|hf
  · rw [abs_of_nonneg (sub_nonneg.mpr hf)] at hl
    exact far_pair h a u v hl hu hv
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hf)] at hl
    refine le_trans (far_pair h a v u hl hv hu) (le_of_eq ?_)
    exact integral_congr_ae (.of_forall fun y => by unfold w Wits.Variation.P;ring)

end Wits.Gaussian.V13.FixedPath
