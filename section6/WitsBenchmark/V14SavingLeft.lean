/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCone_M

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

theorem split_mass (p : Parameters) (r : ℝ) :
    p.source (Iic r) ≠ 0 ∧ p.source (Iic r)ᶜ ≠ 0 := by
  constructor
  · intro hh
    have h₁ := gaussianReal_absolutelyContinuous' 0 p.Vpos (measure_mono_null Iio_subset_Iic_self hh)
    simp at h₁
  · rw [compl_Iic]
    intro hh
    have h₁ := gaussianReal_absolutelyContinuous' 0 p.Vpos hh
    simp at h₁

theorem mass_one (μ : Measure ℝ) [IsProbabilityMeasure μ] : (∫ y, density μ y) = 1 := by
  have hp : Integrable (Function.uncurry (fun x y => gaussianPDFReal x 1 y))
      (μ.prod (volume : Measure ℝ)) := by
    apply (integrable_prod_iff (by
      apply Measurable.aestronglyMeasurable; unfold Function.uncurry gaussianPDFReal; fun_prop)).mpr
    refine ⟨.of_forall fun x => integrable_gaussianPDFReal x 1,?_⟩
    have ha (x y : ℝ) : 0 < gaussianPDFReal x 1 y := phi_pos x y
    simp only [Function.uncurry,Real.norm_eq_abs,abs_of_pos (ha _ _),
      integral_gaussianPDFReal_eq_one _ one_ne_zero]
    exact integrable_const (μ:=μ) (1:ℝ)
  unfold density
  rw [← integral_integral_swap hp]
  simp [integral_gaussianPDFReal_eq_one _ one_ne_zero]

theorem normalization (ht : Measurable T) (r : ℝ) :
    (∫ y, Packet.P p.source (Iic r) T y) =
      (1-p.source.real (Ioi r))/p.source.real (Ioi r) := by
  letI := cond_isProbabilityMeasure (split_mass p r).1
  letI : IsProbabilityMeasure (kept p.source (Iic r) T) := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  have h₁ := measureReal_compl (μ:=p.source) (measurableSet_Ioi (a:=r))
  rw [compl_Ioi,probReal_univ] at h₁
  simp only [Packet.P,integral_const_mul,mass_one,mul_one,mass,compl_Iic,h₁]

theorem left_input (ht : Measurable T) (hl : ∀ x < r, T x ≤ u-g) :
    (∀ y, g ≤ u-H p.source (Iic r) T y) ∧
    (∀ᵐ x ∂ProbabilityTheory.cond p.source (Iic r), g ≤ u-T x) := by
  constructor
  · intro y
    linarith only [kept_upper (split_mass p r).1 ht hl y]
  · have he : ∀ᵐ x ∂p.source, x ≠ r := by simp [ae_iff]
    filter_upwards [ae_cond_mem measurableSet_Iic,he.filter_mono cond_absolutelyContinuous.ae_le]
      with x hxx hne
    linarith only [hl x (lt_of_le_of_ne hxx hne)]

theorem left_formula (ht : Measurable T) (r u z : ℝ) :
    U p.source (Iic r) T u z = (1/p.source.real (Ioi r))*
      ∫ x in Iic r, (u-T x)*exp (-(u-T x)*z-(u-T x)^2/2) ∂p.source := by
  have ha := (split_mass p r).1
  have h₀ := left_equation ha ht u z 0
  simp only [mul_zero,sub_zero,term_exp] at h₀
  rw [← h₀,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  have hn : p.source.real (Iic r) ≠ 0 :=
    (ENNReal.toReal_pos ha (measure_ne_top _ _)).ne'
  unfold mass
  rw [compl_Iic]
  change _ / _ * ((p.source.real (Iic r))⁻¹ * _) = _
  have hm : p.source.real (Ioi r) ≠ 0 := (ENNReal.toReal_pos (by simpa only [compl_Iic] using (split_mass p r).2) (measure_ne_top _ _)).ne'
  field_simp [hn,hm]

theorem U_anti (ht : Measurable T) (hl : ∀ x < r, T x ≤ u-g) (hg : 0 < g) :
    (∀ z, 0 < U p.source (Iic r) T u z) ∧ Antitone (U p.source (Iic r) T u) := by
  obtain ⟨ha,hb⟩ := split_mass p r
  obtain ⟨hh,hx⟩ := left_input (p:=p) ht hl
  have h₀ (z : ℝ) : 0 < U p.source (Iic r) T u z :=
    mul_pos (div_pos (P_pos ha hb ht _) (phi_pos _ _)) (hg.trans_le (hh _))
  refine ⟨h₀,fun a b hab => (decay ha hb ht hx hg hab).trans ?_⟩
  exact mul_le_of_le_one_right (h₀ _).le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hg.le (sub_nonpos.mpr hab)))

end Wits.Gaussian.V14.Saving
