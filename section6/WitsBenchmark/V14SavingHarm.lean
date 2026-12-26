/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingRows
public import WitsBenchmark.PracHarm
public import WitsBenchmark.PracOverlap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

def tick (i : ℕ) : ℝ := -6+(i:ℝ)/250
def floorPdf (u a b : ℝ) := min (φ u a) (φ u b)
def pay (v n z : ℝ) := harm (φ 0 z) (n*φ v z)
def short (v n : ℝ) (i : ℕ) :=
  harm (floorPdf 0 (tick i) (tick (i+1))) (n*floorPdf v (tick i) (tick (i+1)))
def shortSum (v n : ℝ) := ∑ i ∈ Finset.range 5000, (1/250:ℝ)*short v n i

theorem pdf_low (u : ℝ) (hz : z ∈ Ioc a b) : floorPdf u a b ≤ φ u z := by
  have hx := hz.1.le
  have hy := hz.2
  by_cases h : z ≤ u
  · apply (min_le_left _ _).trans
    simp only [φ,normalize,W]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) norm_pos.le
  apply (min_le_right _ _).trans
  simp only [φ,normalize,W]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) norm_pos.le

theorem low_pos (u a b : ℝ) : 0 < floorPdf u a b := lt_min (phi_pos _ _) (phi_pos _ _)

theorem pay_pos (hn : 0 < n) (v z : ℝ) : 0 < pay v n z := by
  have h₁ := phi_pos 0 z
  have h₂ := phi_pos v z
  unfold pay harm
  positivity

theorem pay_int (hn : 0 < n) (v : ℝ) : Integrable (pay v n) := by
  have hh (x : ℝ) : Continuous (φ x) := by unfold φ gaussianPDFReal; fun_prop
  apply (integrable_gaussianPDFReal 0 1).mono'
  · apply Measurable.aestronglyMeasurable
    unfold pay harm
    have h₁ := (hh 0).measurable
    have h₂ := (hh v).measurable
    fun_prop
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_pos (pay_pos hn _ _)]
  simpa [pay,φ] using Charge.harmonic_min (phi_pos 0 z).le (mul_pos hn (phi_pos v z)).le 1

theorem short_bound (hn : 0 < n) (v : ℝ) (i : ℕ) :
    (1/250:ℝ)*short v n i ≤ ∫ z in tick i..tick (i+1), pay v n z := by
  have h : tick (i+1)-tick i = 1/250 := by unfold tick; push_cast;ring
  have h₁ : tick i ≤ tick (i+1) := by linarith
  rw [intervalIntegral.integral_of_le h₁]
  have hp : (∫ _z in Ioc (tick i) (tick (i+1)), short v n i) =
      (1/250:ℝ)*short v n i := by
    rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h₁),h,smul_eq_mul]
  rw [← hp]
  apply setIntegral_mono_on (integrable_const _) (pay_int hn v).integrableOn measurableSet_Ioc
  intro z hz
  exact Charge.harmonic_mono (low_pos _ _ _).le (mul_pos hn (low_pos _ _ _)).le
    (pdf_low 0 hz) (mul_le_mul_of_nonneg_left (pdf_low v hz) hn.le)

theorem short_lower (hn : 0 < n) (v : ℝ) : 0 ≤ shortSum v n ∧ shortSum v n ≤ overlap v n := by
  have hi := pay_int hn v
  have hh : ∀ i < 5000, IntervalIntegrable (pay v n) volume (tick i) (tick (i+1)) :=
    fun _ _ => hi.intervalIntegrable
  have he := intervalIntegral.sum_integral_adjacent_intervals hh
  rw [show tick 0 = -6 by norm_num [tick],show tick 5000 = 14 by norm_num [tick],
    intervalIntegral.integral_of_le (by norm_num)] at he
  refine ⟨Finset.sum_nonneg (fun i _ => ?_),?_⟩
  · have hp := low_pos 0 (tick i) (tick (i+1))
    have hq := low_pos v (tick i) (tick (i+1))
    unfold short harm
    positivity
  apply le_trans _ (setIntegral_le_integral (s:=Ioc (-6:ℝ) 14) hi
    (.of_forall fun z => (pay_pos hn v z).le))
  rw [← he]
  exact Finset.sum_le_sum (fun i _ => short_bound hn v i)

end Wits.Gaussian.V14.Saving
