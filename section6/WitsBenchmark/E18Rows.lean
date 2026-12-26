/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Tail
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Claim E.18. At a real phase the observation integral can be exchanged with the
cell integrals, so that the force is the usual sum over cells and cuts. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem dom_integrable {B : ℝ} (h0 : 0 ≤ B) : Integrable (fun y : ℝ => Real.exp (B-|y|)) := by
  rw [←integrableOn_univ,←union_compl_self (remote B),Shape.remote_compl h0]
  exact (remote_exp h0).1.union (Continuous.continuousOn (by fun_prop)).integrableOn_Icc

namespace Shape
variable {m : ℕ} {S : Shape m} {U : Set ℂ} {B : ℝ} {I : Set ℝ}

/-- The gradient row and the cost row with all observations. -/
def rowC (S : Shape m) (i : Fin (m+1)) (x : ℂ) (z : ℝ) : ℂ :=
  0.04*S.gapC i x z+∫ y : ℝ, slopeK (S.signal i x z-S.fit x y) (y-S.signal i x z)
def costC (S : Shape m) (i : Fin (m+1)) (x : ℂ) (z : ℝ) : ℂ :=
  0.04*S.gapC i x z^2+∫ y : ℝ, S.cutRow i x y z

theorem Good.Inner.bell_dom {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) (y : ℝ) :
    ∃ β : ℝ, 0 ≤ β ∧ (|y|+47)*β ≤ 43*Real.exp (B-|y|) ∧
      ∀ i, ∀ z ∈ Icc (-1:ℝ) 1, ‖bell (y-S.signal i x z)‖ ≤ β := by
  have hU := hi.mem hx
  rcases le_or_gt |y| B with hy|hy
  · refine ⟨0.401,by norm_num,?_,fun i z hz => h.bell_flat i y hU hz⟩
    have h₁ : 1 ≤ Real.exp (B-|y|) := Real.one_le_exp (by linarith only [hy])
    linarith only [h₁,hy,h.high]
  refine ⟨0.401*Real.exp (-((|y|-B+14.4)^2/2)),by positivity,?_,fun i z hz => ?_⟩
  · have hf := far_point hy h.low h.high
    have hP : 0 ≤ (|y|+47)*(0.401*Real.exp (-((|y|-B+14.4)^2/2))) := by positivity
    have he := Real.exp_pos (B-|y|)
    have hw := hi.wide
    generalize (0.401*Real.exp (-((|y|-B+14.4)^2/2))) = u at hf hP ⊢
    have h₂ : 1*((|y|+47)*u) ≤ 4*(|y|+46)*7e6*((|y|+47)*u) :=
      mul_le_mul_of_nonneg_right (by linarith only [hw,hy]) hP
    linarith only [hf,h₂,he]
  -- same computation as for the full line
  have h₁ : (S.signal i x z).im^2 ≤ 0.03^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.03)]; exact h.signalIm i x hU z hz)
  have h₂ : |y|-B+14.4 ≤ |y-(S.signal i x z).re| := by
    have := abs_sub_abs_le_abs_sub y (S.signal i x z).re
    linarith only [this,hi.edge i x hU z hz]
  have h₃ : (|y|-B+14.4)^2 ≤ (y-(S.signal i x z).re)^2 := by
    rw [←sq_abs (y-_)]
    exact pow_le_pow_left₀ (by linarith only [hy]) h₂ 2
  rw [bell_norm,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub,neg_sq]
  have h₄ : Real.exp (-((y-(S.signal i x z).re)^2/2)+(S.signal i x z).im^2/2) ≤
      1.002*Real.exp (-((|y|-B+14.4)^2/2)) := by
    rw [add_comm,Real.exp_add]
    exact mul_le_mul (small_exp (by linarith only [h₁])) (Real.exp_le_exp.mpr (by linarith only [h₃]))
      (Real.exp_pos _).le (by norm_num)
  have h₅ := Real.exp_pos (-((|y|-B+14.4)^2/2))
  refine (mul_le_mul root_upper h₄ (Real.exp_pos _).le (by norm_num)).trans ?_
  linarith only [h₅]

theorem Good.Inner.cell_dom {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) (y : ℝ)
    (i : Fin (m+1)) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    ‖slopeK (S.signal i x z-S.fit x y) (y-S.signal i x z)‖ ≤ 1e6*Real.exp (B-|y|) ∧
    ‖S.cutRow i x y z‖ ≤ 1e6*Real.exp (B-|y|) ∧
    ‖S.cellRow i x y z‖ ≤ 1.02e7*Real.exp (B-|y|) := by
  have hU := hi.mem hx
  obtain ⟨β,h0,hd,hβ⟩ := hi.bell_dom hx y
  have he := h.error_bound i (hi.real_region hx y) hz
  have h₁ := slopeK_bound he (h.distance i y hU hz) (hβ i z hz)
  have h₂ := costK_bound he (hβ i z hz)
  have hy := mul_nonneg (abs_nonneg y) h0
  have h₃ : ‖slopeK (S.signal i x z-S.fit x y) (y-S.signal i x z)‖ ≤ 1e6*Real.exp (B-|y|) := by
    refine h₁.trans ?_
    linarith only [hd,hy,h0]
  refine ⟨h₃,?_,?_⟩
  · refine h₂.trans ?_
    linarith only [hd,hy,h0]
  rw [cellRow,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
  refine (mul_le_mul (mul_le_mul (h.dens_bound i hU hz) (by linarith only [h.ellUp i x hU z hz] :
    2*‖S.ell i x z‖ ≤ 20) (by positivity) (by norm_num)) h₃ (norm_nonneg _) (by norm_num)).trans ?_
  linarith only [Real.exp_pos (B-|y|)]

theorem Good.Inner.pair_cont {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I)
    {F : ℂ → ℝ × ℝ → ℂ} (hF : Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ region U B} F) :
    Continuous (F x) :=
  hF.1.comp_continuous (f := fun p : ℝ × ℝ => ((x:ℂ),p)) (by fun_prop) fun p => hi.real_region hx p.1

theorem Good.slope_holo (h : S.Good U B) (i : Fin (m+1)) :
    Holo {q : ℂ × (ℝ × ℝ) | (q.1,q.2.1) ∈ region U B}
      (fun x p => slopeK (S.signal i x p.2-S.fit x p.1) (p.1-S.signal i x p.2)) :=
  slopeK_holo ((h.lift (h.holoR i)).sub h.fit_lift) (h.obs.sub (h.lift (h.holoR i)))

theorem Good.Inner.cell_swap {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I)
    (i : Fin (m+1)) : ∫ y : ℝ, ∫ z in (-1:ℝ)..1, S.cellRow i x y z =
      ∫ z in (-1:ℝ)..1, ∫ y : ℝ, S.cellRow i x y z := by
  simp only [intervalIntegral.integral_of_le (show (-1:ℝ) ≤ 1 by norm_num)]
  refine integral_integral_swap ?_
  have hc := hi.pair_cont hx (h.cellRow_holo i)
  have hd : Integrable (fun p : ℝ × ℝ => (1.02e7*Real.exp (B-|p.1|))*(1:ℝ))
      (volume.prod (volume.restrict (Ioc (-1:ℝ) 1))) :=
    Integrable.mul_prod (ν := volume.restrict (Ioc (-1:ℝ) 1))
      ((dom_integrable h.low).const_mul 1.02e7) (integrable_const (1:ℝ))
  refine hd.mono' hc.aestronglyMeasurable ?_
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc (-1:ℝ) 1} := measurable_snd measurableSet_Ioc
  have ha : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume.restrict (Ioc (-1:ℝ) 1))), p.2 ∈ Ioc (-1:ℝ) 1 := by
    refine Measure.ae_prod_mem_iff_ae_ae_mem hm |>.mpr (ae_of_all _ fun y => ?_)
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [ha] with p hp
  rw [mul_one]
  exact (hi.cell_dom hx p.1 i (Ioc_subset_Icc_self hp)).2.2

theorem Good.Inner.cut_integrable {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I)
    (i : Fin (m+1)) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) : Integrable (fun y : ℝ => S.cutRow i x y z) := by
  refine ((dom_integrable h.low).const_mul 1e6).mono' ?_ (ae_of_all _ fun y =>
    (hi.cell_dom hx y i hz).2.1)
  exact ((hi.pair_cont hx (h.cutRow_holo i)).comp (g := _)
    (f := fun y : ℝ => (y,z)) (by fun_prop)).aestronglyMeasurable

theorem Good.Inner.slope_integrable {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I)
    (i : Fin (m+1)) {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    Integrable (fun y : ℝ => slopeK (S.signal i x z-S.fit x y) (y-S.signal i x z)) := by
  refine ((dom_integrable h.low).const_mul 1e6).mono' ?_ (ae_of_all _ fun y =>
    (hi.cell_dom hx y i hz).1)
  exact ((hi.pair_cont hx (h.slope_holo i)).comp (g := _)
    (f := fun y : ℝ => (y,z)) (by fun_prop)).aestronglyMeasurable

theorem Good.Inner.cell_integrable {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I)
    (i : Fin (m+1)) : Integrable (fun y : ℝ => ∫ z in (-1:ℝ)..1, S.cellRow i x y z) := by
  refine ((dom_integrable h.low).const_mul (1.02e7*2)).mono' ?_ (ae_of_all _ fun y => ?_)
  · have hc : Continuous (Function.uncurry fun (y z : ℝ) => S.cellRow i x y z) :=
      hi.pair_cont hx (h.cellRow_holo i)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc (-1)
      1).aestronglyMeasurable
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun z => S.cellRow i x y z)
    (C := 1.02e7*Real.exp (B-|y|)) (a := -1) (b := 1) fun z hz => by
      rw [uIoc_of_le (by norm_num)] at hz
      exact (hi.cell_dom hx y i (Ioc_subset_Icc_self hz)).2.2
  norm_num at h₁ ⊢
  linarith only [h₁]

theorem Good.effort_cell (h : S.Good U B) (i : Fin (m+1)) {x : ℂ} (hx : x ∈ U) :
    Continuous (fun z => S.dens i x z*(2*S.ell i x z)*(0.04*S.gapC i x z)) := by
  have h₀ {f : ℂ → ℝ → ℂ} (hf : Holo (U ×ˢ (univ : Set ℝ)) f) : Continuous (f x) :=
    hf.1.comp_continuous (f := fun z : ℝ => (x,z)) (by fun_prop) fun _ => ⟨hx,mem_univ _⟩
  have h₁ := h₀ (h.dens_holo i)
  have h₂ := h₀ (h.holoE i)
  have h₃ := h₀ (h.holoR i)
  have h₄ := h₀ (h.holoX i)
  unfold gapC
  fun_prop

/-- The full force as a sum over cells and cuts. -/
theorem Good.Inner.full_split {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) :
    S.full x = (∑ i, ∫ z in (-1:ℝ)..1, S.dens i x z*(2*S.ell i x z)*S.rowC i x z) +
      ∑ k : Fin m, S.cutMass k x*S.speed k x*
        (S.costC k.castSucc x 1-S.costC k.succ x (-1)) := by
  have h1 : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h2 : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have hU := hi.mem hx
  have hj (k : Fin m) : Integrable (fun y : ℝ => S.cutMass k x*S.speed k x*
      (S.cutRow k.castSucc x y 1-S.cutRow k.succ x y (-1))) :=
    ((hi.cut_integrable hx _ h1).sub (hi.cut_integrable hx _ h2)).const_mul _
  have h₁ : ∫ y : ℝ, S.line x y = (∑ i, ∫ z in (-1:ℝ)..1, ∫ y : ℝ, S.cellRow i x y z) +
      ∑ k : Fin m, S.cutMass k x*S.speed k x*
        ((∫ y : ℝ, S.cutRow k.castSucc x y 1)-∫ y : ℝ, S.cutRow k.succ x y (-1)) := by
    unfold line
    rw [integral_add (integrable_finsetSum _ fun i _ => hi.cell_integrable hx i)
      (integrable_finsetSum _ fun k _ => hj k),integral_finsetSum _ fun i _ => hi.cell_integrable hx i,
      integral_finsetSum _ fun k _ => hj k]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => hi.cell_swap hx i
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul,integral_sub (hi.cut_integrable hx _ h1) (hi.cut_integrable hx _ h2)]
  have h₂ (i : Fin (m+1)) : (∫ z in (-1:ℝ)..1, S.dens i x z*(2*S.ell i x z)*S.rowC i x z) =
      (∫ z in (-1:ℝ)..1, S.dens i x z*(2*S.ell i x z)*(0.04*S.gapC i x z)) +
        ∫ z in (-1:ℝ)..1, ∫ y : ℝ, S.cellRow i x y z := by
    have he (z : ℝ) : S.dens i x z*(2*S.ell i x z)*S.rowC i x z =
        S.dens i x z*(2*S.ell i x z)*(0.04*S.gapC i x z)+∫ y : ℝ, S.cellRow i x y z := by
      unfold cellRow
      rw [integral_const_mul,rowC,mul_add]
    simp only [he]
    refine intervalIntegral.integral_add ((h.effort_cell i hU).intervalIntegrable _ _) ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hc := hi.pair_cont hx (h.cellRow_holo i)
    have hd : Integrable (fun p : ℝ × ℝ => (1:ℝ)*(1.02e7*Real.exp (B-|p.2|)))
        ((volume.restrict (Ioc (-1:ℝ) 1)).prod volume) :=
      Integrable.mul_prod (μ := volume.restrict (Ioc (-1:ℝ) 1)) (integrable_const (1:ℝ))
        ((dom_integrable h.low).const_mul 1.02e7)
    have hp : Integrable (fun p : ℝ × ℝ => S.cellRow i x p.2 p.1)
        ((volume.restrict (Ioc (-1:ℝ) 1)).prod volume) := by
      refine hd.mono' (hc.comp continuous_swap).aestronglyMeasurable ?_
      have hm : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioc (-1:ℝ) 1} := measurable_fst measurableSet_Ioc
      have ha : ∀ᵐ p ∂((volume.restrict (Ioc (-1:ℝ) 1)).prod (volume : Measure ℝ)),
          p.1 ∈ Ioc (-1:ℝ) 1 := by
        refine Measure.ae_prod_mem_iff_ae_ae_mem hm |>.mpr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
        exact ae_of_all _ fun _ => hz
      filter_upwards [ha] with p hp
      rw [one_mul]
      exact (hi.cell_dom hx p.2 i (Ioc_subset_Icc_self hp)).2.2
    exact hp.integral_prod_left
  rw [full,effort,h₁,Finset.sum_congr rfl fun i _ => h₂ i,Finset.sum_add_distrib,add_add_add_comm]
  congr 1
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [costC,costC]
  ring

end Shape
end Wits.Gaussian.V14.Interpolation.Extension
