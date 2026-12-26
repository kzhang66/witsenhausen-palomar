/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14InlineTransferTilt
public import WitsBenchmark.V14InlineTransferJensen

@[expose] public section

/-! ### V14InlineTransferPosterior -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {V W : Ω → ℝ} {z e : ℝ}

theorem avg_A (hv : MemLp V 2 ν) (hw : MemLp W 2 ν)
    (hd : sqrt (∫ x, (V x-W x)^2 ∂ν) ≤ e) (hz : 0 ≤ z)
    (ha : Integrable (fun x => A z (V x)) ν) :
    exp (z*((∫ x, W x ∂ν)-e)-(sqrt (∫ x, W x^2 ∂ν)+e)^2/2) ≤
      ∫ x, A z (V x) ∂ν := by
  have hs := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  have hf := hv.integrable (by norm_num)
  have hh := mean_error hv hw hd
  refine le_trans ?_ (exp_lower ((hf.const_mul z).sub (hs.div_const 2)) ha)
  rw [Real.exp_le_exp]
  rw [integral_sub (hf.const_mul _) (hs.div_const _),integral_const_mul,integral_div]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hh.1).1 hz,(Real.sqrt_le_iff.mp hh.2).2]

theorem ratio_eq (ν : Measure Ω) (V : Ω → ℝ) (z α : ℝ)
    (ha : Integrable (fun x => A z (V x)) ν)
    (hn : Integrable (fun x => N z (V x)) ν)
    (hv : 0 < ∫ x, A z (V x) ∂ν) :
    (∫ x, (α+V x)*Gaussian.W (α+z) (α+V x) ∂ν) /
      (∫ x, Gaussian.W (α+z) (α+V x) ∂ν) =
      α + (∫ x, N z (V x) ∂ν) / (∫ x, A z (V x) ∂ν) := by
  have he (x : Ω) :
      Gaussian.W (α+z) (α+V x) = exp (-(z^2)/2)*A z (V x) := by
    unfold Gaussian.W A
    rw [← exp_add]
    congr 1
    ring
  have hf (x : Ω) : (α+V x)*(exp (-(z^2)/2)*A z (V x)) =
      exp (-(z^2)/2)*(α*A z (V x)+N z (V x)) := by unfold N;ring
  simp_rw [he,hf]
  rw [integral_const_mul,integral_const_mul,
    integral_add (ha.const_mul α) hn,integral_const_mul]
  field_simp [hv.ne']

theorem mix_lower {m : ℝ} (hv : MemLp V 2 ν) (hm : (∫ x, V x ∂ν)=m) (y : ℝ)
    (ha : Integrable (fun x => Gaussian.W y (V x)) ν) :
    exp (-(∫ x, (V x-m)^2 ∂ν)/2)*Gaussian.W y m ≤ ∫ x, Gaussian.W y (V x) ∂ν := by
  have hf := hv.integrable (by norm_num)
  have ht := hv.sub (memLp_const m)
  have hi : Integrable (fun x => (V x-m)^2) ν :=
    (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).mp ht
  have hr : Integrable (fun x => (m-y)*(V x-m)) ν :=
    (hf.sub (integrable_const m)).const_mul _
  let F := fun x => (V x-m)^2 + 2*((m-y)*(V x-m)) + (y-m)^2
  have hF : Integrable F ν := (hi.add (hr.const_mul 2)).add (integrable_const _)
  have he (x : Ω) : Gaussian.W y (V x) = exp (-(F x)/2) := by
    unfold Gaussian.W F; congr 1; ring
  simp_rw [he] at ha ⊢
  refine le_trans ?_ (exp_lower (hF.neg.div_const 2) ha)
  rw [Gaussian.W,← exp_add,Real.exp_le_exp]
  have hi' : Integrable (fun x => (V x-m)^2 + 2*((m-y)*(V x-m))) ν :=
    hi.add (hr.const_mul 2)
  simp only [F,Pi.neg_apply]
  rw [integral_div,integral_neg,integral_add hi' (integrable_const _),
    integral_add hi (hr.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub hf (integrable_const _),hm]
  simp only [integral_const,probReal_univ,one_smul,sub_self,mul_zero,add_zero]
  apply le_of_eq;ring

end Wits.Gaussian.V14.InlineTransfer
end
end

/-! ### V14InlineTransferTaylor -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {V W : Ω → ℝ} {z v w l u M e : ℝ}

theorem taylor_N (hv : v ∈ Icc l u) (hw : w ∈ Icc l u)
    (hh : ∀ y ∈ Icc l u, |N₂ z y| ≤ M) :
    N z v ≤ N z w + |N₁ z w| * |v-w| + M/2*(v-w)^2 := by
  let f := fun x => -N z x
  have hf (x : ℝ) : HasDerivAt f (-N₁ z x) x := (N_deriv z x).neg
  have he : deriv f = fun x => -N₁ z x := funext fun x => (hf x).deriv
  have ht (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : w+t*(v-w) ∈ Icc l u := by
    constructor
    · linarith only [mul_nonneg ht.1 (sub_nonneg.mpr hv.1),
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hw.1)]
    linarith only [mul_nonneg ht.1 (sub_nonneg.mpr hv.2),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hw.2)]
  have h := Variation.phase (j:=f) (d:=w) (s:=v) (c:= -M) (e:= |N₁ z w|)
    (by
      intro t h
      have hd := (N₁_deriv z (w+t*(v-w))).neg
      erw [he,hd.deriv]
      exact ⟨(hf _).differentiableAt,hd.differentiableAt,
        neg_le_neg ((le_abs_self _).trans (hh _ (ht t h)))⟩)
    (by rw [he,abs_neg])
  unfold f at h
  rw [sq_abs] at h
  linarith only [h]

theorem avg_N (hv : MemLp V 2 ν) (hw : MemLp W 2 ν)
    (hd : sqrt (∫ x, (V x-W x)^2 ∂ν) ≤ e)
    (hi : Integrable (fun x => N z (V x)) ν) (hj : Integrable (fun x => N z (W x)) ν)
    (hm : MemLp (fun x => N₁ z (W x)) 2 ν)
    (hh : ∀ y ∈ Icc l u, |N₂ z y| ≤ M) (hn : 0 ≤ M)
    (hs : ∀ᵐ x ∂ν, V x ∈ Icc l u ∧ W x ∈ Icc l u) :
    (∫ x, N z (V x) ∂ν) ≤ (∫ x, N z (W x) ∂ν) +
      e*sqrt (∫ x, N₁ z (W x)^2 ∂ν) + M/2*e^2 := by
  have h₁ : MemLp (fun x => |N₁ z (W x)|) 2 ν := by
    simpa only [Real.norm_eq_abs] using hm.norm
  have h₂ : MemLp (fun x => |V x - W x|) 2 ν := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hv.sub hw).norm
  have h₃ : Integrable (fun x => |N₁ z (W x)| * |V x-W x|) ν := h₁.integrable_mul h₂
  have h₄ : Integrable (fun x => (V x-W x)^2) ν :=
    (memLp_two_iff_integrable_sq (hv.sub hw).aestronglyMeasurable).mp (hv.sub hw)
  have h₅ := integral_mono_ae hi ((hj.add h₃).add (h₄.const_mul (M/2))) (by
    filter_upwards [hs] with x hx
    exact taylor_N hx.1 hx.2 hh)
  simp only [Pi.add_apply] at h₅
  have h₆ : Integrable (fun x => N z (W x)+|N₁ z (W x)| * |V x-W x|) ν := hj.add h₃
  rw [integral_add h₆ (h₄.const_mul _),integral_add hj h₃,integral_const_mul] at h₅
  refine h₅.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · have hm' := product_bound h₁ h₂
    simp only [sq_abs] at hm'
    exact (le_abs_self _).trans (hm'.trans (by rw [mul_comm e];gcongr))
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mp hd).2 (by positivity)

end Wits.Gaussian.V14.InlineTransfer
end
end
