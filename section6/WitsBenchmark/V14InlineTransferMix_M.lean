/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14InlineTransferDensity

@[expose] public section

/-! ### V14InlineTransferMix -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {V : Ω → ℝ} {a y r m c l u : ℝ}

theorem gaussian_min (hr : r ∈ Icc l u) (y : ℝ) :
    min (Gaussian.W y l) (Gaussian.W y u) ≤ Gaussian.W y r := by
  unfold Gaussian.W
  rcases le_total y r with h|h
  · apply (min_le_right ..).trans
    rw [Real.exp_le_exp]
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h)
      (sub_le_sub hr.2 (le_refl y)) 2]
  apply (min_le_left ..).trans
  rw [Real.exp_le_exp]
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr h)
    (sub_le_sub (le_refl y) hr.1) 2]

theorem density6 (hv : MemLp V 2 ν) (hm : 0 ≤ m) (hc : c ≤ 2)
    (hr : a+(∫ x, V x ∂ν) ∈ Icc l u) (hs : (∫ x, V x^2 ∂ν) ≤ c) (y : ℝ) :
    m*(1-c/2)*unitFactor*min (Gaussian.W y l) (Gaussian.W y u) ≤
      density ν (fun x => a+V x) m y := by
  have h₀ := hv.integrable (by norm_num)
  have hi : (∫ x, a+V x ∂ν) = a+∫ x, V x ∂ν := by
    rw [integral_add (integrable_const _) h₀];simp
  refine le_trans ?_ (density_lower ((memLp_const a).add hv) hm
    hi ((variance_bound (α:=a) hv).trans hs) y)
  exact mul_le_mul_of_nonneg_left (gaussian_min hr y)
    (mul_nonneg (mul_nonneg hm (by linarith only [hc])) norm_pos.le)

theorem mixture {P B f g t h k i H L : ℝ}
    (hP : 0 < P) (hf : P ≤ f) (hg : 0 ≤ g) (ht : 0 ≤ t) (hB : g ≤ B)
    (hh : h ≤ L) (hi : i ≤ L) (hk : k ≤ H) (hL : L ≤ H) :
    (f*h+g*k+t*i)/(f+g+t) ≤ H-(H-L)*P/(P+B) := by
  have hb : 0 ≤ B := hg.trans hB
  have hu : 0 < f+g+t := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (hP.trans_le hf) hg) ht
  have hs : P*g ≤ (f+t)*B := mul_le_mul (hf.trans (le_add_of_nonneg_right ht))
    hB hg (by linarith only [ht,hf,hP])
  have hv : f*h+g*k+t*i ≤ f*L+g*H+t*L := add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hh (hP.le.trans hf)) (mul_le_mul_of_nonneg_left hk hg))
    (mul_le_mul_of_nonneg_left hi ht)
  refine le_trans (div_le_div_of_nonneg_right hv hu.le) ?_
  rw [div_le_iff₀ hu,sub_mul,div_mul_eq_mul_div,le_sub_iff_add_le,← le_sub_iff_add_le',
    div_le_iff₀ (by positivity : 0 < P+B)]
  linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hL)]

theorem mixture_simple {f g t h k i H : ℝ}
    (hf : 0 < f) (hg : 0 ≤ g) (ht : 0 ≤ t)
    (hh : h ≤ H) (hi : i ≤ H) (hk : k ≤ H) :
    (f*h+g*k+t*i)/(f+g+t) ≤ H := by
  rw [div_le_iff₀ (by positivity : 0 < f+g+t)]
  linarith only [mul_le_mul_of_nonneg_left hh hf.le,
    mul_le_mul_of_nonneg_left hi ht,mul_le_mul_of_nonneg_left hk hg]

end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferUpper -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {V : Ω → ℝ} {y α r m c l u : ℝ}

theorem exp_second {z B : ℝ} (hb : 0 ≤ B) (hz : z ≤ B) :
    exp z ≤ 1+z+exp B/2*z^2 := by
  let f := fun x => x-exp x
  have he : deriv f = fun x => 1-exp x := by
    funext x
    exact ((hasDerivAt_id' x).sub (Real.hasDerivAt_exp x)).deriv
  have h := Variation.phase (j:=f) (d:=0) (s:=z) (c:= -exp B) (e:=0)
    (by
      intro t ht
      have hp := (Real.hasDerivAt_exp (0+t*(z-0))).const_sub 1
      rw [he,hp.deriv]
      refine ⟨((hasDerivAt_id' _).sub (Real.hasDerivAt_exp _)).differentiableAt,
        hp.differentiableAt,neg_le_neg (exp_le_exp.mpr ?_)⟩
      linarith only [mul_le_mul_of_nonneg_left hz ht.1,mul_le_mul_of_nonneg_right ht.2 hb])
    (by simp [he])
  simp only [f,sub_zero,exp_zero,sq_abs] at h
  linarith only [h]

def allowance : ℝ := 6.62^2*exp (0.123*6.62)/2

theorem envelope {x : ℝ} (hx : -0.123 ≤ x-r) (hr : r-y ∈ Icc (0:ℝ) 6.62) :
    Gaussian.W y x ≤ Gaussian.W y r*(1+(y-r)*(x-r)+allowance*(x-r)^2) := by
  have hb : (y-r)*(x-r) ≤ 0.123*6.62 := by
    linarith only [mul_le_mul_of_nonneg_left hx hr.1,hr.2]
  have hh := exp_second (by norm_num : (0:ℝ) ≤ 0.123*6.62) hb
  have ht := pow_le_pow_left₀ hr.1 hr.2 2
  refine le_trans (b:=Gaussian.W y r * exp ((y-r)*(x-r))) ?_
    (mul_le_mul_of_nonneg_left (hh.trans ?_) (Wpos _ _).le)
  · unfold Gaussian.W
    rw [← exp_add,exp_le_exp]
    linarith only [sq_nonneg (x-r)]
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_right ht
    (mul_nonneg (exp_pos (0.123*6.62)).le (sq_nonneg (x-r)))]

theorem density_upper (hv : MemLp V 2 ν) (hm : 0 ≤ m) (hr : (∫ x, V x ∂ν)=r)
    (hc : (∫ x, (V x-r)^2 ∂ν) ≤ c) (hx : ∀ᵐ x ∂ν, -0.123 ≤ V x-r)
    (hy : r-y ∈ Icc (0:ℝ) 6.62) :
    density ν V m y ≤ m*unitFactor*Gaussian.W y r*(1+c*allowance) := by
  have hi : Integrable (fun x => Gaussian.W y (V x)) ν := by
    apply (integrable_const (1:ℝ)).mono'
    · exact (Wcont y).comp_aestronglyMeasurable hv.aestronglyMeasurable
    exact .of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (Wpos _ _)]
      exact Wle _ _
  have ht := hv.sub (memLp_const r)
  have hs : Integrable (fun x => (V x-r)^2) ν :=
    (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mp ht
  have hf := hv.integrable (by norm_num)
  have hl : Integrable (fun x => (y-r)*(V x-r)) ν := (hf.sub (integrable_const r)).const_mul _
  have hq : Integrable (fun x => 1+(y-r)*(V x-r)) ν := (integrable_const 1).add hl
  have hh := integral_mono_ae hi ((hq.add (hs.const_mul allowance)).const_mul (Gaussian.W y r))
    (hx.mono fun _ h => envelope h hy)
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add hq (hs.const_mul _),integral_add (integrable_const _) hl,
    integral_const_mul,integral_const_mul,integral_sub hf (integrable_const _),hr] at hh
  simp only [integral_const,probReal_univ,one_smul,sub_self,mul_zero,add_zero] at hh
  unfold density
  rw [mul_assoc (m*unitFactor)]
  apply mul_le_mul_of_nonneg_left (hh.trans ?_) (mul_nonneg hm norm_pos.le)
  apply mul_le_mul_of_nonneg_left _ (Wpos _ _).le
  rw [mul_comm c]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by unfold allowance; positivity))

end Wits.Gaussian.V14.InlineTransfer
end
end
