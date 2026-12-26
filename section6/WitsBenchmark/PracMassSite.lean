/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracHatPrice_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

open Central

theorem pair_integral (hf : Integrable f) (x : ℝ) :
    Integrable (fun t => f (x+t)+f (x-t)) ∧
    (∫ t in Ici (0:ℝ), f (x+t)+f (x-t)) = ∫ t, f t := by
  let g := fun t => f (x+t)
  have hi : Integrable g :=
    ((measurePreserving_add_left volume x).integrable_comp hf.aestronglyMeasurable).mpr hf
  have hj : Integrable (fun t => g (-t)) :=
    ((Measure.measurePreserving_neg volume).integrable_comp hi.aestronglyMeasurable).mpr hi
  have hv : (fun t => f (x+t)+f (x-t)) = fun t => g t+g (-t) := by
    ext t;rw [sub_eq_add_neg]
  rw [hv]
  refine ⟨hi.add hj,?_⟩
  have he : (fun t => (Iic (0:ℝ)).indicator g (-t)) =
      (Ici 0).indicator (fun t => g (-t)) := by ext; simp [indicator]
  have hu : (∫ t in Ici 0, g (-t)) = ∫ t in Iic 0, g t := by
    rw [← integral_indicator measurableSet_Ici,← he,integral_neg_eq_self _ volume,
      integral_indicator measurableSet_Iic]
  rw [integral_add hi.integrableOn hj.integrableOn,hu,integral_Ici_eq_integral_Ioi,
    add_comm,← setIntegral_union
      (disjoint_left.mpr fun _ hx hy => not_lt_of_ge (mem_Iic.mp hx) (mem_Ioi.mp hy))
      measurableSet_Ioi hi.integrableOn hi.integrableOn]
  simpa [g] using (integral_add_left_eq_self (μ:=volume) f x)

set_option backward.isDefEq.respectTransparency false in
theorem mass_site (hs : p.σ=5) (x : ℝ) :
    dens p x*factor x ≤ mass p 0.04 x := by
  let F := fun y => dens p y*hat 0.04 x y
  have hi : Integrable F := by
    have ht := hat_int p.source (by norm_num : (0:ℝ) < 0.04) x
    rw [source,gaussianReal_of_var_ne_zero _ p.Vpos,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)] at ht
    simp only [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),smul_eq_mul] at ht
    exact ht
  have hm : mass p 0.04 x = ∫ y, F y := by
    rw [mass,source,integral_gaussianReal_eq_integral_smul p.Vpos]
    simp only [F,dens,smul_eq_mul]
  have hn (t : ℝ) : 0 ≤ F t := mul_nonneg (gaussianPDFReal_nonneg ..) (hat_nonneg ..)
  obtain ⟨hj,he⟩ := pair_integral hi x
  have hc : Continuous (fun y => 2*dens p x*area x y) := by unfold area lower;fun_prop
  have hq : (∫ y in Icc (0:ℝ) 0.04, 2*dens p x*area x y) = dens p x*factor x := by
    rw [integral_const_mul,area_eq];ring
  rw [hm,← he,← hq]
  refine le_trans ?_ (setIntegral_mono_set hj.integrableOn
    (.of_forall fun y => add_nonneg (hn _) (hn _))
    (Filter.Eventually.of_forall (fun _ h => h.1) :
      (Icc (0:ℝ) 0.04: Set ℝ) ≤ᵐ[volume] Ici 0))
  apply setIntegral_mono_on (hc.continuousOn.integrableOn_compact isCompact_Icc)
    hj.integrableOn measurableSet_Icc
  intro y hy
  have hy' : 0 ≤ 1-y/0.04 := sub_nonneg.mpr ((div_le_one (by norm_num)).mpr hy.2)
  simp only [F,hat,add_sub_cancel_left,sub_sub_cancel_left,abs_neg,abs_of_nonneg hy.1,
    max_eq_left hy',area]
  linarith only [mul_le_mul_of_nonneg_right (density_lower hs x y) hy']

end Wits.Gaussian.Local.Sites
