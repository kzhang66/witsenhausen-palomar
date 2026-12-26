/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP55LaterCommon
public import WitsBenchmark.PracDrift
public import WitsBenchmark.PracCharges
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

-- V14AdjacentIBP.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Local.Low Local.Scatter
variable {ρ ξ τ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ] [IsProbabilityMeasure τ]
variable {n e G₁ G₂ D₁ D₂ : ℝ}

theorem Blend.growth (h : Blend μ ν ρ ξ a m n) (hs : Strip ν w b) (hw : 2*w ≤ 2) (ha : exp (-40) ≤ a) (z : ℝ) :
    |post μ z| ≤ 2*|z|+12 ∧ 0 ≤ deriv (post μ) z ∧ deriv (post μ) z ≤ (|z|+12)^2 := by
  have hh := strip_loss hs hw ha (h.major z).1
  rw [projection μ z z] at hh
  have hz := Zpos μ z
  have hl : (post μ z-z)^2 ≤ (|z|+12)^2 := by
    apply le_of_mul_le_mul_right _ hz
    linarith only [hh,loss_nonneg μ z (post μ z)]
  have ht : |post μ z-z| ≤ |z|+12 := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [sq_abs]
  rw [(posterior_variance μ z).deriv]
  refine ⟨?_,div_nonneg (loss_nonneg _ _ _) hz.le,(div_le_iff₀ hz).mpr ?_⟩
  · linarith only [ht,
      show |post μ z| ≤ |post μ z-z|+|z| from by simpa using abs_add_le (post μ z-z) z]
  linarith only [hh,mul_nonneg (sq_nonneg (z-post μ z)) hz.le]


theorem Blend.tail_zero (h : Blend μ ν ρ ξ a m n) (hs : Strip ν w b) (hw : 2*w ≤ 2) (ha : exp (-40) ≤ a) :
    Avg (edgeD (tail (post μ) (post ν)) (tailRate (post μ) (post ν))) 0 := by
  have h1 : Nice (post ν) := (nice_const (2*w)).le (post_cont ν).measurable hs.abs_mean
  have h2 : Nice (deriv (post ν)) := by
    apply (nice_const (w^2)).le (measurable_deriv _)
    intro x
    rw [abs_of_nonneg (hs.var_bounds _).1]
    exact (hs.var_bounds _).2.2
  have h3 : Nice (post μ) := (((nice_const 2).mul nice_id.abs).add (nice_const 12)).le
    (post_cont μ).measurable (fun z => (h.growth hs hw ha z).1)
  have h4 : Nice (deriv (post μ)) := by
    apply (nice_id.abs.add (nice_const 12)).sq.le (measurable_deriv _)
    intro x
    rw [abs_of_nonneg (h.growth hs hw ha _).2.1]
    exact (h.growth hs hw ha _).2.2
  exact avg_edge (C_nice.mul (h3.sub h1))
    ((nice_id.mul (h3.sub h1)).add (C_nice.mul (h4.sub h2)))
    (tail_deriv (fun z => (posterior_variance ν z).differentiableAt)
      (fun z => (posterior_variance μ z).differentiableAt))
    (by norm_num [tail,C]) (by norm_num [tail,C])


def reduced (μ ν : Measure ℝ) (z : ℝ) :=
  change 0 z (post ν z) (post μ z-post ν z) +
    edgeD (tail (post μ) (post ν)) (tailRate (post μ) (post ν)) z

theorem Blend.avg_reduced (h : Blend μ ν ρ ξ a m n) (hs : Strip ν w b) (hw : 2*w ≤ 2)
    (ha : exp (-40) ≤ a) :
    Avg (reduced μ ν) (deriv (deriv (R (post μ))) 0/2 - deriv (deriv (R (post ν))) 0/2) := by
  have hi := avg_change (post_cont μ) (show (0:ℝ) ≤ 12 by norm_num)
    (fun z => (h.growth hs hw ha z).1) (post_cont ν) (show 0 ≤ 2*w by linarith [hs.pos])
    (fun z => (hs.abs_mean z).trans (le_add_of_nonneg_left (by positivity))) 0
  simp only [zero_add] at hi
  exact (hi.plus (h.tail_zero hs hw ha)).congr (fun _ => rfl) (add_zero _)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem reduced_meas (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Measurable (reduced μ ν) := by
  have h1 := (post_cont μ).measurable
  have h2 := (post_cont ν).measurable
  have h3 := measurable_deriv (post μ)
  have h4 := measurable_deriv (post ν)
  have h5 : Measurable (fluxD (tail (post μ) (post ν)) (tailRate (post μ) (post ν))) := by
    unfold fluxD tail tailRate C
    fun_prop
  have h6 : Measurable (fun z => change 0 z (post ν z) (post μ z-post ν z)) := by
    unfold change
    fun_prop
  exact h6.add (h5.sub (h5.indicator measurableSet_Ioo))
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentRestore.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Local.Low Local.Scatter
variable {ρ ξ τ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ] [IsProbabilityMeasure τ]
variable {n e G₁ G₂ D₁ D₂ : ℝ}

def sideCost (w D e G : ℝ) (f : ℝ → ℝ) (z : ℝ) :=
  if z < 1 then (2*z+2*|C z| *(2*w))*(f z+f (-z))+|C z| *(f z^2+f (-z)^2)
  else amount w D e G z (f z)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem reduced_formula (hz : 0 ≤ z) :
    reduced μ ν z =
      C z*((post μ z-post ν z)^2+2*post ν z*(post μ z-post ν z))-2*z*(post μ z-post ν z)+
      (if z<1 then 0 else z*(post μ z-post ν z)+C z*(deriv (post μ) z-deriv (post ν) z)-
      z*C z*(post μ z-post ν z)) := by
  rw [reduced,change,sub_zero]
  by_cases h : z < 1
  · rw [edge_inside (by rwa [abs_of_nonneg hz]),if_pos h]; rfl
  rw [edge_outside (by rw [abs_of_nonneg hz];exact le_of_not_gt h),if_neg h,tailRate,tail,C]
  ring

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem reduced_reverse (hz : 0 ≤ z) :
    reduced μ ν (-z) =
      C z*((-(post μ (-z)-post ν (-z)))^2+2*(-post ν (-z))*(-(post μ (-z)-post ν (-z))))-
        2*z*(-(post μ (-z)-post ν (-z)))+
      (if z<1 then 0 else z*(-(post μ (-z)-post ν (-z)))+
        C z*(deriv (post μ) (-z)-deriv (post ν) (-z))-
        z*C z*(-(post μ (-z)-post ν (-z)))) := by
  rw [reduced,change,sub_zero]
  by_cases h : z < 1
  · rw [edge_inside (by rwa [abs_neg,abs_of_nonneg hz]),if_pos h,C]
    ring
  rw [edge_outside (by rw [abs_neg,abs_of_nonneg hz];exact le_of_not_gt h),if_neg h,tailRate,tail]
  unfold C
  ring

theorem Blend.pair (h : Blend μ ν ρ ξ a m n) (hs : Strip ν w b) (hw : 2*w ≤ 2)
    (hf : Separated ρ ν 1 D₁ G₁) (hr : Separated ξ ν (-1) D₂ G₂)
    (hD₁ : 4.2 ≤ D₁) (hD₂ : 4.2 ≤ D₂) (hG₁ : 4.2 ≤ G₁) (hG₂ : 4.2 ≤ G₂)
    (hb : b ≤ 1) (hm : (∫ x, x ∂ν) ≤ e)
    (hP : ∀ y, pull μ ν ρ m 1 y ≤ f y) (hQ : ∀ y, pull μ ν ξ n (-1) (-y) ≤ g y)
    (hz : 0 ≤ z) :
    -(sideCost w D₁ b G₁ f z+sideCost w D₂ e G₂ g z) ≤ reduced μ ν (-z)+reduced μ ν z := by
  have h₁ := oriented_cost hs.pos hw (hf.pull_nn h.pos z) (hr.pull_nn h.neg z) (h.delta z)
    hz (hs.abs_mean z) (fun _ => (hs.mean z).1) (hP z)
    (show pull μ ν ξ n (-1) z ≤ g (-z) by simpa using hQ (-z)) hD₂ hG₂ (h.variance hs hf hr z)
  have he : -(post μ (-z)-post ν (-z)) = pull μ ν ξ n (-1) (-z)-pull μ ν ρ m 1 (-z) := by
    rw [h.delta,neg_sub]
  have h₂ := oriented_cost (r:=deriv (post μ) (-z)-deriv (post ν) (-z)) (D₁:=D₂) (G₁:=G₂) hs.pos hw (hr.pull_nn h.neg (-z))
    (hf.pull_nn h.pos (-z)) he hz (show |-post ν (-z)| ≤ 2*w by
      rw [abs_neg]; exact hs.abs_mean _) (show 1 ≤ z → -e ≤ -post ν (-z) from
      fun hh => neg_le_neg ((hs.reverse (by linarith)).trans hm)) (hQ z) (hP (-z))
    hD₁ hG₁ (by linarith only [h.variance hs hf hr (-z)])
  rw [reduced_formula hz,reduced_reverse hz]
  unfold sideCost
  by_cases hh : z < 1
  · simp only [if_pos hh,fee] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  simp only [if_neg hh] at h₁ h₂ ⊢
  linarith only [h₁,h₂]
end Wits.Gaussian.V14.Adjacent

end
end
-- V14AdjacentLower.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent
open Parameters Transfer Central Local
open scoped Real
open Real (exp log)
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {p : Parameters} {S T h f g : ℝ → ℝ}
variable {x y z t s r a b c m k v u d w θ ε δ ℓ A B M F G L U H D P V W q j η σ α β : ℝ}
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Local.Low Local.Scatter
variable {ρ ξ τ : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ] [IsProbabilityMeasure τ]
variable {n e G₁ G₂ D₁ D₂ : ℝ}

theorem side_integrable (hf : Measurable f) (hb : ∀ z, |f z| ≤ 2*|z|+14) (w D e G : ℝ) :
    IntegrableOn (sideCost w D e G f) (Ioi 0) noise := by
  have h₁ := ((nice_const 2).mul nice_id.abs).add (nice_const 14)
  have h₂ := h₁.le hf hb
  have h₃ : Nice (fun z => f (-z)) := h₁.le (hf.comp measurable_neg)
    (fun z => by simpa using hb (-z))
  have hk := nice_const (D-e-w^2/G)
  have h₄ : Nice (sideCost w D e G f) :=
    Nice.cases (s:=fun z => z < 1) measurableSet_Iio
      ((((nice_const 2).mul nice_id).add (((nice_const 2).mul C_nice.abs).mul
        (nice_const (2*w)))).mul (h₂.add h₃) |>.add (C_nice.abs.mul (h₂.sq.add h₃.sq)))
      ((nice_id.sub (C_nice.mul (hk.sub nice_id))).positive.mul h₂)
  exact h₄.int.integrableOn

theorem Blend.restoration (h : Blend μ ν ρ ξ a m n) (hs : Strip ν w b) (hw : 2*w ≤ 2)
    (ha : exp (-40) ≤ a)
    (hf : Separated ρ ν 1 D₁ G₁) (hr : Separated ξ ν (-1) D₂ G₂)
    (hD₁ : 4.2 ≤ D₁) (hD₂ : 4.2 ≤ D₂) (hG₁ : 4.2 ≤ G₁) (hG₂ : 4.2 ≤ G₂)
    (hb : b ≤ 1) (hm : (∫ x, x ∂ν) ≤ e)
    (hP : ∀ y, pull μ ν ρ m 1 y ≤ f y) (hQ : ∀ y, pull μ ν ξ n (-1) (-y) ≤ g y)
    (hF : Measurable f) (hB : ∀ z, |f z| ≤ 2*|z|+14)
    (hR : Measurable g) (hA : ∀ z, |g z| ≤ 2*|z|+14) :
    1-(2+2*w*max (2*w-b) b)*(∫ z, deriv (post ν) z ∂noise) -
      ((∫ z in Ioi 0, sideCost w D₁ b G₁ f z ∂noise)+
       (∫ z in Ioi 0, sideCost w D₂ e G₂ g z ∂noise)) ≤
      deriv (deriv (R (post μ))) 0/2 := by
  have h₁ := h.avg_reduced hs hw ha
  have h₂ := reflection (reduced_meas μ ν) h₁.1
  have h₃ := side_integrable hF hB w D₁ b G₁
  have h₄ := side_integrable hR hA w D₂ e G₂
  have h₅ : -(∫ z in Ioi 0, sideCost w D₁ b G₁ f z+sideCost w D₂ e G₂ g z ∂noise) ≤
      ∫ z, reduced μ ν z ∂noise := by
    rw [h₂.2,← integral_add h₂.1.integrableOn h₁.1.integrableOn,← integral_neg]
    apply integral_mono_ae (h₃.add h₄).neg (h₂.1.integrableOn.add h₁.1.integrableOn)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using
      h.pair hs hw hf hr hD₁ hD₂ hG₁ hG₂ hb hm hP hQ (le_of_lt hz)
  rw [h₁.2,integral_add h₃ h₄] at h₅
  have h₆ := hs.curve_lower (x:=0) ⟨neg_nonpos.mpr hs.back,sub_nonneg.mpr hs.front⟩
  simp only [sub_zero,add_zero,zero_add] at h₆
  linarith only [h₅,h₆]
end Wits.Gaussian.V14.Adjacent

end
end

-- V14StableMixture.lean
section

/-! E.16. Translate by the tested signal rather than an imposed
incoming endpoint. This keeps both outer gaps in the physical
source coordinates before making any improved slope estimate. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
open Outer Outer.Debit Outer.Debit.Late
set_option maxHeartbeats 7000000
set_option maxRecDepth 42000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {x y u v a b q ℓ r : ℝ} {A : Set ℝ}

def law (p : Parameters) (T : ℝ → ℝ) (u : ℝ) := p.source.map (fun w => T w-u)
def part (p : Parameters) (T : ℝ → ℝ) (u : ℝ) (A : Set ℝ) :=
  (ProbabilityTheory.cond p.source A).map (fun w => T w-u)

theorem part_probability (ht : T ∈ p.canonical) (h : p.source A ≠ 0) (u : ℝ) :
    IsProbabilityMeasure (part p T u A) := by
  letI := cond_isProbabilityMeasure h
  exact (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance

theorem part_rescale (T : ℝ → ℝ) (u : ℝ) (h : p.source A ≠ 0) (hm : Measurable T) :
    ENNReal.ofReal (p.source.real A) • part p T u A =
      (p.source.restrict A).map (fun w => T w-u) := by
  rw [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _),part,ProbabilityTheory.cond,
    Measure.map_smul _ (show AEMeasurable (fun w => T w-u) _ from (hm.sub measurable_const).aemeasurable),smul_smul,ENNReal.mul_inv_cancel h (measure_ne_top _ _),one_smul]

theorem part_middle (p : Parameters) (h : ℓ < r) : p.source (Ioc ℓ r) ≠ 0 := by
  intro he
  have hh := interval_mass_pos p h
  rw [Measure.real,he,ENNReal.toReal_zero] at hh
  exact lt_irrefl _ hh

theorem part_right (p : Parameters) (r : ℝ) : p.source (Ioi r) ≠ 0 := by
  simpa only [compl_Iic] using (Saving.split_mass p r).2

theorem part_blend (ht : T ∈ p.canonical) (h : ℓ < r) (u : ℝ) :
    Blend (law p T u) (part p T u (Ioc ℓ r)) (part p T u (Ioi r))
      (part p T u (Iic ℓ)) (p.source.real (Ioc ℓ r))
      (p.source.real (Ioi r)) (p.source.real (Iic ℓ)) := by
  have hs : Measurable (fun x => T x-u) := ht.1.sig.sub measurable_const
  refine ⟨interval_mass_pos p h,measureReal_nonneg,measureReal_nonneg,?_⟩
  rw [part_rescale T u (part_middle p h) ht.1.sig,part_rescale T u (part_right p r) ht.1.sig,
    part_rescale T u (Saving.split_mass p ℓ).1 ht.1.sig,
    ←Measure.map_add _ _ hs,←Measure.map_add _ _ hs,
    ←Measure.restrict_union Ioc_disjoint_Ioi_same measurableSet_Ioi,
    Ioc_union_Ioi_eq_Ioi h.le,←compl_Ioi,Measure.restrict_add_restrict_compl measurableSet_Ioi]
  rfl

theorem law_post (ht : T ∈ p.canonical) (u : ℝ) :
    post (law p T u) = fun z => p.fit T (u+z)-u := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  funext z
  have h := translate_receiver (p.source.map T) u z
  rw [Measure.map_map (show Measurable (fun v => v-u) by fun_prop) ht.1.sig] at h
  exact h

theorem law_half (ht : T ∈ p.canonical) (u : ℝ) :
    deriv (deriv (R (post (law p T u)))) 0 = deriv (deriv (R (p.fit T))) u := by
  have he : R (post (law p T u)) = fun x => R (p.fit T) (u+x) := by
    rw [law_post ht]
    funext x
    unfold R
    apply integral_congr_ae
    filter_upwards with z
    rw [←add_assoc,show x-(p.fit T (u+x+z)-u)=u+x-p.fit T (u+x+z) by ring]
  have hd : deriv (R (post (law p T u))) = centeredGrad (p.fit T) u := by
    rw [he]
    funext x
    simpa only [mul_one,centeredGrad,Function.comp_def] using
      (((Local.Low.actual ht).diff (u+x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_add u)).deriv
  rw [hd,(grad_deriv ht u 0).deriv,add_zero]

def halfWidth (T : ℝ → ℝ) (ℓ r : ℝ) := (leftSignal T r-T ℓ)/2

theorem strip_at (ht : T ∈ p.canonical) (hw : T ℓ < leftSignal T r)
    (hu : u ∈ Icc (T ℓ) (leftSignal T r)) :
    Strip (part p T u (Ioc ℓ r)) (halfWidth T ℓ r) (u-T ℓ) := by
  have hm : Monotone T := (Gain.target ht).inc.monotone
  have hs : Measurable (fun w => T w-u) := ht.1.sig.sub measurable_const
  refine ⟨half_pos (sub_pos.mpr hw),sub_nonneg.mpr hu.1,
    by unfold halfWidth; linarith only [hu.2],?_⟩
  apply (ae_map_iff hs.aemeasurable measurableSet_Icc).mpr
  have he : ∀ᵐ x ∂p.source, x ≠ r := by simp [ae_iff]
  filter_upwards [ae_cond_mem measurableSet_Ioc,he.filter_mono cond_absolutelyContinuous.ae_le]
    with x hx he'
  have h₁ := hm (le_of_lt hx.1)
  have h₂ : T x ≤ leftSignal T r := le_csSup (hm.map_bddAbove bddAbove_Iio)
    (mem_image_of_mem T (lt_of_le_of_ne hx.2 he'))
  unfold halfWidth
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem outer_parts (ht : T ∈ p.canonical) (hw : T ℓ < leftSignal T r)
    (hu : u ∈ Icc (T ℓ) (leftSignal T r))
    (hl : 4.2 < T ℓ-leftSignal T ℓ) (hr : 4.2 < T r-leftSignal T r)
    (h : ℓ < r) :
    Separated (part p T u (Ioi r)) (part p T u (Ioc ℓ r)) 1 (T r-u) 4.2 ∧
    Separated (part p T u (Iic ℓ)) (part p T u (Ioc ℓ r)) (-1) (u-leftSignal T ℓ) 4.2 := by
  letI := part_probability ht (part_middle p h) u
  have hm : Monotone T := (Gain.target ht).inc.monotone
  have hs : Measurable (fun w => T w-u) := ht.1.sig.sub measurable_const
  have hb := strip_at ht hw hu
  constructor
  · refine hb.right_gap (by norm_num) ?_
    apply (ae_map_iff hs.aemeasurable (measurableSet_Ici.inter measurableSet_Ici)).mpr
    filter_upwards [ae_cond_mem measurableSet_Ioi] with x hx
    have h₁ := hm (le_of_lt hx)
    change T r-u ≤ T x-u ∧ 4.2+(2*halfWidth T ℓ r-(u-T ℓ)) ≤ T x-u
    unfold halfWidth
    exact ⟨by linarith only [h₁],by linarith only [h₁,hr]⟩
  refine hb.left_gap (by norm_num) ?_
  apply (ae_map_iff hs.aemeasurable (measurableSet_Iic.inter measurableSet_Iic)).mpr
  have he : ∀ᵐ x ∂p.source, x ≠ ℓ := by simp [ae_iff]
  filter_upwards [ae_cond_mem measurableSet_Iic,he.filter_mono cond_absolutelyContinuous.ae_le]
    with x hx he'
  have h₂ : T x ≤ leftSignal T ℓ := le_csSup (hm.map_bddAbove bddAbove_Iio)
    (mem_image_of_mem T (lt_of_le_of_ne hx he'))
  change T x-u ≤ -(u-leftSignal T ℓ) ∧ T x-u ≤ -4.2-(u-T ℓ)
  exact ⟨by linarith only [h₂],by linarith only [h₂,hl]⟩

theorem branch_data (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b) :
    ℓ < a+q ∧ T ℓ < leftSignal T (a+q) ∧ 2 * halfWidth T ℓ (a+q) ≤ 2 ∧
    Real.exp (-40) ≤ p.source.real (Ioc ℓ (a+q)) := by
  have hq : 0 ≤ q := by linarith only [hs.advance.1]
  have hl := (limits a).1.trans hi.length.1
  have h := hs.reached.slab q ⟨hq,le_rfl⟩
  simp [sideValue] at h
  have hm := (mass_ranges hp (L:=a-ℓ) (q:=q) ⟨by linarith only [hi.first],ha⟩
    (by linarith only [hl]) hq).1
  rw [sub_sub_cancel] at hm
  exact ⟨by linarith only [hl,hq],by linarith only [h.2.1,hi.offset.1],
    by unfold halfWidth; linarith only [h.2.2.1,hi.offset.2],hm.le⟩

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

-- V14StablePrices.lean
section

/-! Lower curvature from the three conditional laws, with both
exterior contributions retained at the actual tested signal. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Transfer Central Local Local.Low Local.Scatter Trace Saving.Near
set_option maxHeartbeats 9500000
set_option maxRecDepth 45000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {x y u v a b q ℓ r : ℝ} {A : Set ℝ}

theorem pull_measurable (μ ν ρ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (m e : ℝ) :
    Measurable (pull μ ν ρ m e) := by
  have h₁ : Continuous (Z μ) := continuous_iff_continuousAt.mpr fun y => (Zderiv μ y).continuousAt
  have h₂ : Continuous (Z ρ) := continuous_iff_continuousAt.mpr fun y => (Zderiv ρ y).continuousAt
  have h₃ : Continuous (Wits.Gaussian.M ρ) :=
    continuous_iff_continuousAt.mpr fun y => (Mderiv ρ y).continuousAt
  exact (measurable_const.mul (measurable_const.mul
    (h₃.measurable.sub ((post_cont ν).measurable.mul h₂.measurable)))).div h₁.measurable

def price (p : Parameters) (T : ℝ → ℝ) (ℓ r u : ℝ) :=
  let w := halfWidth T ℓ r
  let h := u-T ℓ
  let ν := part p T u (Ioc ℓ r)
  let μ := law p T u
  let f := pull μ ν (part p T u (Ioi r)) (p.source.real (Ioi r)) 1
  let g := pull μ ν (part p T u (Iic ℓ)) (p.source.real (Iic ℓ)) (-1)
  1-(2+2*w*max (2*w-h) h)*(∫ z, deriv (post ν) z ∂noise) -
    ((∫ z in Ioi 0, sideCost w (T r-u) h 4.2 f z ∂noise)+
     (∫ z in Ioi 0, sideCost w (u-leftSignal T ℓ) (∫ x, x ∂ν) 4.2 (fun y => g (-y)) z ∂noise))

theorem price_floor (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hu : u ∈ Icc (T ℓ) (leftSignal T (a+q))) (hx : u-a ≤ 0.45) :
    price p T ℓ (a+q) u ≤ deriv (deriv (R (p.fit T))) u / 2 := by
  obtain ⟨hl,hw,hw',hm⟩ := branch_data hp ha hi hs
  let r := a+q
  let μ := law p T u
  let ν := part p T u (Ioc ℓ r)
  let ρ := part p T u (Ioi r)
  let ξ := part p T u (Iic ℓ)
  letI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff (ht.1.sig.sub measurable_const).aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure ν := part_probability ht (part_middle p hl) u
  letI : IsProbabilityMeasure ρ := part_probability ht (part_right p r) u
  letI : IsProbabilityMeasure ξ := part_probability ht (Saving.split_mass p ℓ).1 u
  have hb := part_blend ht hl u
  have hs' := strip_at ht hw hu
  obtain ⟨hf,hg⟩ := outer_parts ht hw hu hi.jump hs.incoming.jump hl
  have h₁ : 4.2 ≤ T r-u := by unfold r; linarith only [hu.2,hs.incoming.jump]
  have h₂ : 4.2 ≤ u-leftSignal T ℓ := by linarith only [hu.1,hi.jump]
  have h₃ : u-T ℓ ≤ 1 := by linarith only [hx,hi.offset.2]
  rw [←law_half ht u]
  refine hb.restoration hs' hw' hm hf hg h₁ h₂ le_rfl le_rfl h₃ le_rfl
    (fun _ => le_rfl) (fun _ => le_rfl) (pull_measurable μ ν ρ _ _) ?_
    ((pull_measurable μ ν ξ _ _).comp measurable_neg) ?_
  · intro z
    obtain ⟨hZ,hP,_,hL,_⟩ := hb.major z
    rw [abs_of_nonneg (hf.pull_nn hb.pos z)]
    exact tall_pull hs' hw' hm hZ hb.pos hL hP hf.unit
  intro z
  obtain ⟨hZ,_,hP,_,hL⟩ := hb.major (-z)
  change |pull μ ν ξ (p.source.real (Iic ℓ)) (-1) (-z)| ≤ _
  rw [abs_of_nonneg (hg.pull_nn hb.neg (-z))]
  simpa only [abs_neg] using tall_pull hs' hw' hm hZ hb.neg hL hP hg.unit

theorem centered_price (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hu : x ∈ Icc (T ℓ-a) (leftSignal T (a+q)-a)) (hx : x ≤ 0.45) :
    price p T ℓ (a+q) (a+x) ≤ deriv (centeredGrad (p.fit T) a) x / 2 := by
  rw [(grad_deriv ht _ _).deriv]
  exact price_floor ht hp ha hi hs ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
    (by linarith only [hx])

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end

-- V14StableStage.lean
section

/-! The outward cut uses an additive lower sum. Each later row
requires comparisons only on the realized signal interval. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Transfer Central Local Local.Low Trace Saving.Near
set_option maxHeartbeats 7500000
set_option maxRecDepth 42000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T f g : ℝ → ℝ} {x y u v a b q ℓ r m L s θ w W t : ℝ}

def knots (p : Parameters) (T : ℝ → ℝ) (ℓ r x y m : ℝ) :=
  ∀ u ∈ peaks (R (p.fit T)) x y, m < price p T ℓ r u

theorem price_min (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (hl : T ℓ ≤ x) (hr : y ≤ leftSignal T (a+q)) (hx : y-a ≤ 0.45)
    (h : knots p T ℓ (a+q) x y m) (hu : u ∈ Icc x y) :
    m < deriv (deriv (R (p.fit T))) u / 2 := by
  apply min_test ht _ hu
  intro z hz
  exact (h z hz).trans_le (price_floor ht hp ha hi hs ⟨hl.trans hz.1.1,hz.1.2.trans hr⟩
    (by linarith only [hx,hz.1.2]))

inductive Costs (p : Parameters) (T : ℝ → ℝ) (ℓ r : ℝ) : ℝ → ℝ → ℝ → Prop
  | one {x y m : ℝ} (xy : x < y) (bound : knots p T ℓ r x y m) : Costs p T ℓ r x y (m*(y-x))
  | add {x y z v w : ℝ} (left : Costs p T ℓ r x y v) (right : Costs p T ℓ r y z w) :
      Costs p T ℓ r x z (v+w)

theorem Costs.order (h : Costs p T ℓ r x y v) : x < y := by
  induction h with
  | one h _ => exact h
  | add _ _ hl hr => exact hl.trans hr

theorem Costs.derivative (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (h : Costs p T ℓ (a+q) x y v)
    (hl : T ℓ ≤ x) (hr : y ≤ leftSignal T (a+q)) (hx : y-a ≤ 0.45) :
    2*v < deriv (R (p.fit T)) y - deriv (R (p.fit T)) x := by
  induction h with
  | @one x y m hxy h =>
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ _ hxy
      (Local.Low.actual ht).diff₂.continuous.continuousOn
      (fun z _ => ((Local.Low.actual ht).diff₂ z).hasDerivAt)
    have ht' := price_min ht hp ha hi hs hl hr hx h (Ioo_subset_Icc_self hz)
    have hd : 0 < y-x := sub_pos.mpr hxy
    rw [he] at ht'
    have hf := (lt_div_iff₀ hd).mp (show
      2*m < (deriv (R (p.fit T)) y-deriv (R (p.fit T)) x)/(y-x) by linarith only [ht'])
    linarith only [hf]
  | add h₁ h₂ ih jh =>
    have hh₁ := ih hl (h₂.order.le.trans hr) (by linarith only [h₂.order,hx])
    have hh₂ := jh (hl.trans h₁.order.le) hr hx
    linarith only [hh₁,hh₂]

def stage (p : Parameters) (T : ℝ → ℝ) (ℓ a q w W s θ m : ℝ) :=
  Slopes (centeredArc T a q) (min s (boundSlope a)) θ w W (a-ℓ) q →
    knots p T ℓ (a+q) (T ℓ) (leftSignal T (a+q)) m

structure Stages (p : Parameters) (T : ℝ → ℝ) (ℓ a q : ℝ) : Prop where
  start : a+0.45 ≤ leftSignal T (a+q) →
    ∃ v, Costs p T ℓ (a+q) a (a+0.45) v ∧ 0.4934*0.45 ≤ v
  one : stage p T ℓ a q 0.46 0.45 0.093 0.20 0.4830
  two : stage p T ℓ a q 0.46 0.45 0.080 0.080 0.6157
  three : stage p T ℓ a q 0.38 0.36 0.062 0.062 0.8090
  four : stage p T ℓ a q 0.305 0.29 0.050 0.050 0.8916
  five : stage p T ℓ a q 0.275 0.26 0.045 0.045 0.9139
  six : stage p T ℓ a q 0.265 0.25 0.043 0.043 0.92068

theorem first_cut (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (h : Stages p T ℓ a q) :
    Slopes (centeredArc T a q) (min 0.093 (boundSlope a)) 0.20 0.46 0.45 (a-ℓ) q := by
  apply (input_bound ht hk hi hs.reached).cut (centered_row ht hk hi hs.reached)
    hs.reached.upper
  intro hh
  rw [centeredArc,arc,if_pos rfl] at hh
  have hr : a+0.45 ≤ leftSignal T (a+q) := by linarith only [hh]
  obtain ⟨v,hv,hv'⟩ := h.start hr
  have hh' := hv.derivative ht hp ha hi hs (by linarith only [hi.offset.1]) hr (by linarith)
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<2*0.45),centeredGrad,centeredGrad,add_zero]
  linarith only [hh',hv']

theorem row_at (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (h : Stages p T ℓ a q)
    (hv : knots p T ℓ (a+q) (T ℓ) (leftSignal T (a+q)) m)
    (hx : x ∈ Icc (-(a-ℓ)) q) :
    m < deriv (centeredGrad (p.fit T) a) (centeredArc T a q x) / 2 := by
  have hh := ((first_cut ht hp hk ha hi hs h).span q
    ⟨by linarith only [hi.length.1,(limits a).1,hs.advance.1],le_rfl⟩).2
  rw [centeredArc,arc,if_pos rfl] at hh
  have hy : a+x ∈ Icc ℓ (a+q) := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hz := (Set.ext_iff.mp (arc_range ht hk hi hs) _).mp (mem_image_of_mem _ hy)
  rw [(grad_deriv ht _ _).deriv,centeredArc,show a+(arc T a q (a+x)-a)=arc T a q (a+x) by ring]
  exact price_min ht hp ha hi hs le_rfl le_rfl hh hv hz

theorem active_step (h : RowCurve f g L q)
    (hg : ∀ x ∈ Icc (-L) q, m < deriv g (f x)/2) (hm : 0 ≤ m)
    (ht : 0.04 < t*(0.04+m)) :
    ∀ x ∈ Ioo (-L) q, HasDerivAt f (deriv f x) x ∧ deriv f x < t := by
  intro x hx
  have hl := hg _ (Ioo_subset_Icc_self hx)
  have hp : 0 < 0.04+deriv g (f x)/2 := by linarith only [hl,hm]
  have h₁ := h.gradient hx hp
  have hn : 0 < t := pos_of_mul_pos_left (lt_trans (by norm_num) ht) (by linarith)
  refine ⟨h₁.differentiableAt.hasDerivAt,?_⟩
  rw [h₁.deriv,div_lt_iff₀ hp]
  exact ht.trans_le (mul_le_mul_of_nonneg_left (by linarith only [hl]) hn.le)

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
-- V14StableIterated.lean
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Transfer Central Local Local.Low Trace Saving.Near
open Geo.OuterTrial.FineGate Inward.Reach.Joint.LateCheck
set_option maxHeartbeats 9900000
set_option maxRecDepth 45000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {a b q ℓ r : ℝ}

theorem stages_iterate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (h : Stages p T ℓ a q) :
    Slopes (centeredArc T a q) (min 0.04164 (boundSlope a)) 0.04164 0.265 0.25 (a-ℓ) q ∧
    ∀ u ∈ Icc (T ℓ) (leftSignal T (a+q)), 0.92068 < deriv (deriv (R (p.fit T))) u / 2 := by
  have hc := centered_row ht hk hi hs.reached
  have hL := hi.length.2.trans (limits a).2.1
  have hq := hs.reached.upper
  have hl (m : ℝ) (hv : knots p T ℓ (a+q) (T ℓ) (leftSignal T (a+q)) m) :=
    fun x (hx : x ∈ Icc (-(a-ℓ)) q) => row_at ht hp hk ha hi hs h hv hx
  have h₀ := first_cut ht hp hk ha hi hs h
  have h₁ := h₀.update hc.cont (active_step (t:=0.080) hc (hl _ (h.one h₀))
    (by norm_num) (by norm_num)) (by norm_num) (Or.inl le_rfl) (Or.inl le_rfl)
  have h₂ := h₁.update hc.cont (active_step (t:=0.062) hc (hl _ (h.two h₁))
    (by norm_num) (by norm_num)) (by norm_num)
    (Or.inr (by linarith only [hL] : 0.062*(a-ℓ) ≤ 0.38)) (Or.inr (by linarith only [hq] : 0.062*q ≤ 0.36))
  have h₃ := h₂.update hc.cont (active_step (t:=0.050) hc (hl _ (h.three h₂))
    (by norm_num) (by norm_num)) (by norm_num)
    (Or.inr (by linarith only [hL] : 0.050*(a-ℓ) ≤ 0.305)) (Or.inr (by linarith only [hq] : 0.050*q ≤ 0.29))
  have h₄ := h₃.update hc.cont (active_step (t:=0.045) hc (hl _ (h.four h₃))
    (by norm_num) (by norm_num)) (by norm_num)
    (Or.inr (by linarith only [hL] : 0.045*(a-ℓ) ≤ 0.275)) (Or.inr (by linarith only [hq] : 0.045*q ≤ 0.26))
  have h₅ := h₄.update hc.cont (active_step (t:=0.043) hc (hl _ (h.five h₄))
    (by norm_num) (by norm_num)) (by norm_num)
    (Or.inr (by linarith only [hL] : 0.043*(a-ℓ) ≤ 0.265)) (Or.inr (by linarith only [hq] : 0.043*q ≤ 0.25))
  refine ⟨h₅.update hc.cont (active_step (t:=0.04164) hc (hl _ (h.six h₅))
    (by norm_num) (by norm_num)) (by norm_num) (Or.inl le_rfl) (Or.inl le_rfl),?_⟩
  have hr := (h₀.span q ⟨by linarith only [hi.length.1,(limits a).1,hs.advance.1],le_rfl⟩).2
  rw [centeredArc,arc,if_pos rfl] at hr
  exact fun _ hu => price_min ht hp ha hi hs le_rfl le_rfl hr (h.six h₅) hu

theorem stages_low (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (h : Stages p T ℓ a q) : LowBound (p.fit T) (arc T a q) ℓ (a+q) := by
  intro x hx
  exact lt_trans (by norm_num : (23959:ℝ)/26025 < 0.92068)
    ((stages_iterate ht hp hk ha hi hs h).2 _ ((Set.ext_iff.mp (arc_range ht hk hi hs) _).mp
      (mem_image_of_mem _ hx)))

theorem stages_branch (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hl : 6.45 ≤ ℓ) (ha : a ≤ 41)
    (hi : IncomingData T (R (p.fit T)) ℓ a)
    (he : Preceded T (R (p.fit T)) ℓ a) (hs : Step T (R (p.fit T)) a q b)
    (h : Stages p T ℓ a q) :
    BranchResult p (p.fit T) (inverseBranch (R (p.fit T)) a) ℓ (a+q) ∧
    4.6 < T (a+q)-leftSignal T (a+q) ∧ 4.6 < b-a ∧
    Preceded T (R (p.fit T)) (a+q) b :=
  complete_step ht hk hp hl ha hi he hs (stages_low ht hp hk ha hi hs h)

theorem later_by_prices (ht : T ∈ classical.canonical) (h : Passage classical T)
    (hc : ∀ {l a q b}, 6.45 ≤ l → a ≤ 41 →
      IncomingData T (R (classical.fit T)) l a →
      Preceded T (R (classical.fit T)) l a → Step T (R (classical.fit T)) a q b →
      Stages classical T l a q) : LaterOnly classical T := by
  have hk : classical.k^2=0.04 := by norm_num [classical]
  apply (later_iff_critical ht h).mpr
  apply (carry_iff ht hk).mp
  intro l a q b hl ha hi he hs
  exact stages_low ht rfl hk ha hi hs (hc hl ha hi he hs)

end Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored

end
end
