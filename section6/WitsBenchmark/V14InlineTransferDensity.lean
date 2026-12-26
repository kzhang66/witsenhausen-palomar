/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferPacketData

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {V : Ω → ℝ} {y α r m c l u : ℝ}

def density (ν : Measure Ω) (V : Ω → ℝ) (m y : ℝ) :=
  m*unitFactor*(∫ x, Gaussian.W y (V x) ∂ν)

omit [IsProbabilityMeasure ν] in
theorem posterior_eq (hv : Measurable V) (α : ℝ) :
    posterior ν V α = post (ν.map (fun x => α+V x)) := by
  have h : Measurable (fun x => α+V x) := by fun_prop
  funext y
  have hm : Measurable (fun u => u * Gaussian.W y u) := measurable_id.mul (Wcont y).measurable
  rw [posterior,post,M,Z,integral_map h.aemeasurable hm.aestronglyMeasurable,
    integral_map h.aemeasurable (Wcont y).aestronglyMeasurable]

theorem posterior_mono (hv : Measurable V) (α : ℝ) :
    Monotone (posterior ν V α) := by
  have h : Measurable (fun x => α+V x) := by fun_prop
  letI : IsProbabilityMeasure (ν.map (fun x => α+V x)) := (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance
  rw [posterior_eq hv]
  exact post_mono _

theorem variance_bound (hv : MemLp V 2 ν) :
    (∫ x, ((α+V x)-(α+∫ x, V x ∂ν))^2 ∂ν) ≤ ∫ x, V x^2 ∂ν := by
  have hh := hv.integrable (by norm_num)
  have hf := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  let a := ∫ x, V x ∂ν
  have h₁ (x : Ω) : ((α+V x)-(α+a))^2 = V x^2 - 2*a*V x + a^2 := by ring
  change (∫ x, ((α+V x)-(α+a))^2 ∂ν) ≤ _
  simp_rw [h₁]
  have ht : Integrable (fun x => V x^2 - 2*a*V x) ν := hf.sub (hh.const_mul _)
  rw [integral_add ht (integrable_const _),integral_sub hf (hh.const_mul _),integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul]
  unfold a
  linarith only [sq_nonneg (∫ x, V x ∂ν)]

theorem density_lower (hv : MemLp V 2 ν) (hm : 0 ≤ m) (hr : (∫ x, V x ∂ν)=r)
    (hc : (∫ x, (V x-r)^2 ∂ν) ≤ c) (y : ℝ) :
    m*(1-c/2)*unitFactor*Gaussian.W y r ≤ density ν V m y := by
  have hi : Integrable (fun x => Gaussian.W y (V x)) ν := by
    apply (integrable_const (1:ℝ)).mono'
    · exact (Wcont y).comp_aestronglyMeasurable hv.aestronglyMeasurable
    exact .of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (Wpos _ _)]
      exact Wle _ _
  have hh : 1-c/2 ≤ exp (-(∫ x, (V x-r)^2 ∂ν)/2) := by
    apply le_trans _ (add_one_le_exp _)
    linarith only [hc]
  unfold density
  rw [show m*(1-c/2)*unitFactor*Gaussian.W y r = m*unitFactor*((1-c/2)*Gaussian.W y r) by ring]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hh (Wpos _ _).le).trans
    (mix_lower hv hr y hi)) (mul_nonneg hm norm_pos.le)

theorem density5 (hv : MemLp V 2 ν) (hm : 8.05e-11 ≤ m) (hy : 38 ≤ y)
    (hr : 35.90+(∫ x, V x ∂ν) ∈ Icc (35.898:ℝ) 35.901)
    (hc : (∫ x, V x^2 ∂ν) < 0.0006) :
    0.9997*8.04e-11*unitFactor*Gaussian.W y 35.898 ≤ density ν (fun x => 35.90+V x) m y := by
  have h₀ := hv.integrable (by norm_num)
  have hi : (∫ x, 35.90+V x ∂ν) = 35.90+∫ x, V x ∂ν := by
    rw [integral_add (integrable_const _) h₀];simp
  refine le_trans ?_ (density_lower ((memLp_const 35.90).add hv) (by linarith only [hm])
    hi ((variance_bound (α:=35.90) hv).trans hc.le) y)
  refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hm]) norm_pos.le)
    ?_ (Wpos _ _).le (mul_nonneg (by linarith only [hm]) norm_pos.le)
  unfold Gaussian.W
  apply exp_le_exp.mpr
  linarith only [pow_le_pow_left₀ (show 0 ≤ y-(35.90+∫ x, V x ∂ν) by linarith only [hy,hr.2])
    (sub_le_sub le_rfl hr.1) 2]

end Wits.Gaussian.V14.InlineTransfer
