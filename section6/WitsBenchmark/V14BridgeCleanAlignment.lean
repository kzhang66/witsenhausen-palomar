/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeSixCutAlign
public import WitsBenchmark.V14BridgeRowEnergy
public import WitsBenchmark.V14BridgeRadius45

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Central TableBound Transfer
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800
variable {T : ℝ → ℝ} {x : ℝ} {d : Fin 12 → ℝ} {i : Fin 12}


def clean (T : ℝ → ℝ) (d : Fin 12 → ℝ) :=
  Bound classical.source (offStrip T (align d)) 1.47e-9

theorem aligned_small (ht : T ∈ classical.canonical) (hd : narrow d) (hoff : clean T d) :
    Bound classical.source (aligned T (align d)) 2.1e-9 := by
  let Y := align d
  have hf : Bound classical.source (offStrip T Y) 1.47e-9 := hoff
  have hc : Cover Y (patch d) := covers hd
  have hb' : ∀ᵐ x ∂classical.source, x ∈ mid →
      Y x ∈ mid \ moved Y ∧ |I94 x-I94 (Y x)| ≤ 0.04 * |x-Y x| :=
    .of_forall fun _ hx => to_clean hd hx
  let g := mid.indicator (offStrip T Y ∘ Y)
  let e := fun x => aligned T Y x - g x
  have hm : Measurable g := (hf.meas.comp hc.meas).indicator mid_meas
  have hi : Integrable (fun x => g x^2) classical.source := by
    apply (integrable_const (176^2:ℝ)).mono' (hm.pow_const _).aestronglyMeasurable
    filter_upwards [hb'] with x hy
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    unfold g
    by_cases h : x ∈ mid
    · rw [indicator_of_mem h,Function.comp_apply,offStrip,indicator_of_mem (hy h).1,firstError]
      exact (abs_sub _ _).trans (by linarith only [small_signal ht (hy h).1.1,reference_bound (Y x)])
    rw [indicator_of_notMem h,abs_zero];norm_num
  have hg : Bound classical.source g (Real.sqrt 2.001*1.47e-9) := by
    refine ⟨hm,hi,?_⟩
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2.001)]
    exact (transfer (targets hd) hf.int hi).trans
      (mul_le_mul_of_nonneg_left hf.sq (by norm_num))
  have he : Measurable e :=
    ((reference_meas.sub (ht.1.sig.comp hc.meas)).indicator mid_meas).sub hm
  have hl : ∀ᵐ x ∂classical.source, e x^2 ≤ 0.04^2*(x-Y x)^2 := by
    filter_upwards [hb'] with x hx
    unfold e aligned g
    by_cases h : x ∈ mid
    · rw [indicator_of_mem h,indicator_of_mem h,Function.comp_apply,
        offStrip,indicator_of_mem (hx h).1,firstError,sub_sub_sub_cancel_right]
      simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hx h).2 2
    rw [indicator_of_notMem h,indicator_of_notMem h,sub_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hsq := hc.displacement
  have hei : Integrable (fun x => e x ^ 2) classical.source := by
    apply (hsq.const_mul (0.04^2:ℝ)).mono' (he.pow_const _).aestronglyMeasurable
    filter_upwards [hl] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hx
  have hb : Bound classical.source e (0.04*Real.sqrt (∫ x, (x-Y x)^2 ∂classical.source)) := by
    refine ⟨he,hei,?_⟩
    rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),← integral_const_mul]
    exact integral_mono_ae hei (hsq.const_mul _) hl

  have h₁ : Real.sqrt (∫ x, (x-Y x)^2 ∂classical.source) ≤ 4.6e-14 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hc.budgets.2.2.2]⟩
  have h₂ : Real.sqrt 2.001 ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h₃ := hb.weaken (b:=0.04*4.6e-14) (by positivity) (by linarith only [h₁])
  have h := hg.add h₃ (by positivity) (by norm_num)
  rw [show (fun x => g x+e x) = aligned T Y by funext x;unfold e;ring] at h
  exact h.weaken (by positivity) (by linarith only [h₂])

theorem loss_total (ht : T ∈ classical.canonical) (hd : narrow d) (hoff : clean T d) :
    Integrable (loss T) classical.source ∧
    (∫ x, loss T x ∂classical.source) = classical.cost I94 (classical.fit T)-classical.optimum ∧
    (∫ x, loss T x ∂classical.source) ≤ 1.79e-14 := by
  let Y := align d
  let f := fun x => row (classical.k^2) (R (classical.fit T)) x (I94 x)
  let g := fun x => row (classical.k^2) (R (classical.fit T)) x (T x)
  let q := fun x => 4000*aligned T Y x^2+12*|x-Y x|
  have hf : Integrable f classical.source := row_int (feasible_cross ht) _
  have hg : Integrable g classical.source := row_int ht.1 _
  have hδ : Bound classical.source (aligned T Y) 2.1e-9 := aligned_small ht hd hoff
  obtain ⟨_,hy,h1,_⟩ := (covers hd).budgets
  have hq : Integrable q classical.source := (hδ.int.const_mul 4000).add (hy.const_mul 12)
  have h2 : (∫ x, f x - g x ∂classical.source) ≤
      ∫ x, q x + outside.indicator f x ∂classical.source := by
    apply integral_mono_ae (hf.sub hg) (hq.add (hf.indicator outside_meas))
    filter_upwards with x
    change f x - g x ≤ q x + outside.indicator f x
    by_cases h : x ∈ outside
    · rw [indicator_of_mem h]
      have hg0 : 0 ≤ g x := add_nonneg (mul_nonneg classical.Kpos.le (sq_nonneg _)) (R_nn _ _)
      have hq0 : 0 ≤ q x := by unfold q;positivity
      linarith only [hg0,hq0]
    have hm : x ∈ mid := h
    rw [indicator_of_notMem h,add_zero]
    unfold q aligned
    rw [indicator_of_mem hm]
    exact charge_loss ht h (reference45 (le_of_not_gt h)) (Y x)
  have he : (∫ x, f x - g x ∂classical.source) =
      classical.cost I94 (classical.fit T) - classical.optimum := by
    rw [integral_sub hf hg,← ht.2.1,Parameters.cost,J_row (feasible_cross ht),J_row ht.1]
  refine ⟨hf.sub hg,he,?_⟩
  rw [integral_add hq (hf.indicator outside_meas),integral_indicator outside_meas] at h2
  apply h2.trans
  apply le_trans (add_le_add le_rfl (cross_tail ht).le)
  unfold q
  rw [integral_add (hδ.int.const_mul _) (hy.const_mul _),integral_const_mul,integral_const_mul]
  linarith only [h1,hδ.sq]

theorem obs_small (ht : T ∈ classical.canonical) (hd : narrow d) (hoff : clean T d) :
    Bound Reference.law (obsDiff (classical.fit T)) 1.34e-7 ∧
    rms Reference.law (obsDiff (classical.fit T)) < 1.34e-7 := by
  have ha := feasible_cross ht
  obtain ⟨_,heq,h0⟩ := loss_total ht hd hoff
  rw [heq] at h0
  have hs : (∫ w, (obsDiff (classical.fit T) w)^2 ∂Reference.law) =
      classical.cost I94 (classical.fit T)-benchmark :=
    shared_projection classical.source_moment.1 ha _
  have he : (∫ w, (obsDiff (classical.fit T) w)^2 ∂Reference.law) < (1.34e-7)^2 := by
    linarith only [hs,h0,eq_6_4_left]
  have hm : Measurable (obsDiff (classical.fit T)) := by
    have hh := ha.recv
    have hd := (reference_feasible classical).recv
    have hi := ha.sig
    unfold obsDiff executed;fun_prop
  refine ⟨⟨hm,diffSq_int ha (reference_feasible classical),he.le⟩,?_⟩
  exact Real.sqrt_lt' (by norm_num) |>.mpr he

end Wits.Gaussian.V14.Inward
