/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapCrossRaw_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {p : Parameters} {s r g G b v u z : ℝ} {T : ℝ → ℝ}
def cost (T : ℝ → ℝ) (v u z x : ℝ) := (v-u-T x)*W (v-z) (T x)

theorem actual (p : Parameters) (h : Measurable T) (v u z : ℝ) :
    Integrable (cost T v u z) p.source ∧
    (∫ x, cost T v u z x ∂p.source) =
      (v-u)*Z (p.source.map T) (v-z) - M (p.source.map T) (v-z) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance
  have hz := (Zint (p.source.map T) (v-z)).const_mul (v-u)
  have hm := Mint (p.source.map T) (v-z)
  have hi : Integrable (fun y => (v-u-y)*W (v-z) y) (p.source.map T) := by
    simp_rw [sub_mul (v-u)]
    exact hz.sub hm
  refine ⟨(integrable_map_measure hi.aestronglyMeasurable h.aemeasurable).mp hi,?_⟩
  unfold cost
  rw [←integral_map h.aemeasurable hi.aestronglyMeasurable]
  simp_rw [sub_mul (v-u)]
  rw [integral_sub hz hm,integral_const_mul]
  rfl

def lower (s r g G _v u z x : ℝ) :=
  (Ioc s r).indicator (fun _ => (g-u)*gain G z * Real.exp (-z^2/2)) x +
  (Ioi r).indicator (fun _ => g * (-u) * Real.exp (-z^2/2)) x

theorem lower_integrable (p : Parameters) (s r g G v u z : ℝ) :
    Integrable (lower s r g G v u z) p.source :=
  ((integrable_const _).indicator measurableSet_Ioc).add
    ((integrable_const _).indicator measurableSet_Ioi)

theorem lower_nonneg (h : s ≤ r) (hg : 0 ≤ G) (hu : u ≤ g)
    (hb : b ≤ Q p s/Q p r-1) (hw : g*u ≤ (g-u)*(b*gain G z)) :
    0 ≤ ∫ x, lower s r g G v u z x ∂p.source := by
  have hh := (le_div_iff₀ (Q_pos p r)).mp (le_sub_iff_add_le.mp hb)
  have ht : p.source.real (Ioc s r) = Q p s-Q p r := by
    rw [←Ioi_diff_Ioi,measureReal_diff (Ioi_subset_Ioi h) measurableSet_Ioi]
    rfl
  unfold lower
  rw [integral_add ((integrable_const _).indicator measurableSet_Ioc)
    ((integrable_const _).indicator measurableSet_Ioi),integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioi,setIntegral_const,setIntegral_const,smul_eq_mul,
    smul_eq_mul,ht]
  change 0 ≤ _ + Q p r * _
  have h₁ := mul_le_mul_of_nonneg_right (show b*Q p r ≤ Q p s-Q p r by linarith only [hh])
    (show 0 ≤ (g-u)*gain G z * Real.exp (-z^2/2) from mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg hg (Real.exp_pos _).le)) (Real.exp_pos _).le)
  linarith only [h₁,mul_le_mul_of_nonneg_right hw
    (mul_nonneg (Q_pos p r).le (Real.exp_pos (-z^2/2)).le)]

end Gap

end Wits.Gaussian.V14.Outer
