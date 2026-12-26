/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracShiftPrice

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

def roundedG (W a x t : ℝ) :=
  W*(1+0.003*(x-a)^2)+0.038425*(x-move a t)^2-0.000004*(x-move a t)^4
def roundedD (r a x t : ℝ) := profileD r |x-move a t|

theorem fourth_tangent (s e : ℝ) :
    s^4-4*s^3*e ≤ (s-e)^4 := by
  linarith only [mul_nonneg (sq_nonneg e) (add_nonneg (sq_nonneg (e-2*s))
    (show 0 ≤ 2*s^2 by positivity))]

theorem move_g (W a x : ℝ) :
    Integrable (roundedG W a x) uniform ∧
    (∫ t, roundedG W a x t ∂uniform) ≤ Local.poly W |x-a|+0.038425*0.04^2/4 := by
  let g := fun e => W*(1+0.003*(x-a)^2)+0.038425*(x-a-e)^2-0.000004*(x-a-e)^4
  have hh (e : ℝ) : g e ≤ g 0+(-2*0.038425*(x-a)+4*0.000004*(x-a)^3)*e+0.038425*e^2 := by
    unfold g
    linarith only [fourth_tangent (x-a) e]
  have he : roundedG W a x=(fun t => g (increment a t)) := by
    ext;unfold roundedG g increment;ring
  have h0 : Local.poly W |x-a|=g 0 := by
    unfold Local.poly g
    rw [sq_abs,show |x-a|^4=(|x-a|^2)^2 by ring,sq_abs]
    ring
  rw [he,h0];exact shift_price a (by norm_num) hh

theorem attained (r s : ℝ) :
    ∃ t ∈ Icc (0:ℝ) 0.972, profileD r s = quadratic r s t := by
  have hc : Continuous (quadratic r s) := by unfold quadratic;fun_prop
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 0.972)) hc.continuousOn
  refine ⟨t,ht,le_antisymm (profile_le _ _ ht) (le_csInf ?_ ?_)⟩
  · exact ⟨_,mem_image_of_mem _ ht⟩
  rintro _ ⟨u,hu,rfl⟩
  exact hm hu

theorem signed_price (r s y : ℝ) (hy : |y| ≤ 0.972) :
    profileD r |s| ≤ r+(0.35-r)*(y/0.972)^2+0.04*(s-y)^2 := by
  apply le_trans (profile_le _ _ (show |y| ∈ Icc (0:ℝ) 0.972 from ⟨abs_nonneg _,hy⟩))
  have ht := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub s y) 2
  rw [sq_abs,sq_abs] at ht
  unfold quadratic
  rw [div_pow,div_pow,sq_abs]
  linarith only [ht]

theorem move_d (r a x : ℝ) :
    Integrable (roundedD r a x) uniform ∧
    (∫ t, roundedD r a x t ∂uniform) ≤ profileD r |x-a|+0.04*0.04^2/4 := by
  obtain ⟨t,ht,he⟩ := attained r |x-a|
  obtain ⟨y,hy,hy'⟩ : ∃ y : ℝ, |y|=t ∧ (x-a-y)^2=(|x-a|-t)^2 := by
    rcases le_total a x with h|h
    · exact ⟨t,abs_of_nonneg ht.1,by rw [abs_of_nonneg (sub_nonneg.mpr h)]⟩
    exact ⟨-t,by rw [abs_neg,abs_of_nonneg ht.1],by rw [abs_of_nonpos (sub_nonpos.mpr h)];ring⟩
  let g := fun e => profileD r |x-a-e|
  have hh (e : ℝ) : g e ≤ g 0+(-0.08*(x-a-y))*e+0.04*e^2 := by
    unfold g
    rw [sub_zero,he,quadratic,← hy',← hy,div_pow,sq_abs,← div_pow]
    linarith only [signed_price r (x-a-e) y (hy.trans_le ht.2)]
  have he' : roundedD r a x=(fun t => g (increment a t)) := by
    ext;unfold roundedD g increment;ring_nf
  rw [he',show profileD r |x-a|=g 0 by unfold g;rw [sub_zero]]
  exact shift_price a (by norm_num) hh

end Wits.Gaussian.Local.Sites
