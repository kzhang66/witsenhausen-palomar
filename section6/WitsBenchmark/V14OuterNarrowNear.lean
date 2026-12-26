/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterNarrowTilted
public import WitsBenchmark.V14OuterNarrowClose

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13
open V13.FixedPath V13.Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ν : Measure Ω} [IsFiniteMeasure ν] {N c d : ℝ}

def DensityBounds (μ ν : Measure Ω) (U V : Ω → ℝ) (a c : ℝ) : Prop :=
  ∀ x, |x| ≤ 2.3 → 0 ≤ excess μ ν U V a c x ∧ excess μ ν U V a c x ≤ threshold |x|

theorem from_table (h : Data μ U V M) (h' : Data ν U V N) (hc : smallCell ν U V a)
    (he : DensityBounds μ ν U V a c) (d : ℝ) :
    LocalRatio (fun x => w μ U V a (c-d) (c+d) (c+x)) (multiplier ν U V a c d)
      (V13.FixedPath.post ν U V a c-c) := by
  have hK : 0 < multiplier ν U V a c d :=
    div_pos (pow_pos (mul_pos norm_pos (Real.exp_pos _)) 2) (mass_pos h' _ _)
  refine ⟨hK,?_⟩
  intro x hx
  have ht := tilt_bounds h' hc c x
  have hl := he x hx
  simp only [proportional h h',narrow,sq_abs]
  rw [show -0.42^2*x^2/8 = -(0.42^2*x^2/8) by ring,Real.exp_neg (0.42^2*x^2/8)]
  exact scalar_ratio hK (Real.exp_pos _) (Real.exp_pos _) ht.1 ht.2
    (le_add_of_nonneg_right hl.1) (add_le_add_right hl.2 1)

theorem same_sign (h : Data μ U V M) (h' : Data ν U V N) (hc : smallCell ν U V a)
    (u v : ℝ) (hd : |v-u| ≤ 0.42) (he : DensityBounds μ ν U V a ((u+v)/2)) :
    0 < ∫ y, w μ U V a u v y*Wits.Variation.P (y-u) (y-v) := by
  let c := (u+v)/2
  let d := (v-u)/2
  have hu : u = c-d := by unfold c d;ring
  have hv : v = c+d := by unfold c d;ring
  have ha : |d| ≤ 0.21 := by
    rw [abs_le] at hd ⊢
    unfold d;constructor <;> linarith
  have hh := from_table h h' hc he d
  change LocalRatio (fun x => w μ U V a (c-d) (c+d) (c+x)) _ _ at hh
  rw [←hu,←hv] at hh
  exact close_pair h a u v c d hu hv ha hh


end Wits.Gaussian.V14.Outer.Narrow
