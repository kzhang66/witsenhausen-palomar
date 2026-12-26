/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP68CutJoint
public import WitsBenchmark.CP77CutScreen
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

-- V14RankFinite.lean
section
/-! E.17. Finite quadrature for the two incident conditional laws.
All bounds use actual source masses, signal means and canonical cuts. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Packet PacketEstimate
open Saving.Near Adjacent Adjacent.OneSided Geo.OuterTrial.FineGate
open Adjacent.OneSided.LaterVerified.Restored V13.Discrete
set_option maxRecDepth 50000
set_option maxHeartbeats 7200000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q r l g y : ℝ}

theorem narrow_turn_tight {ν : Measure ℝ} (h : Narrow ν 0.0102) :
    Narrow (Adjacent.turn ν 0) 0.0102 := by
  refine ⟨⟨by norm_num,by norm_num,by norm_num,?_⟩,?_,?_⟩
  · filter_upwards [turn_limit h 0] with u hu
    obtain ⟨ha,hb⟩ := abs_le.mp hu
    exact ⟨by linarith only [ha],by linarith only [hb]⟩
  · rw [Adjacent.turn,integral_map (by fun_prop)
      (show Measurable (fun x : ℝ => x) by fun_prop).aestronglyMeasurable]
    calc
      _ = ∫ x, (-1:ℝ)*x ∂ν := by simp only [zero_sub,neg_one_mul]
      _ = 0 := by rw [integral_const_mul,h.zero,mul_zero]
  rw [Adjacent.turn,integral_map (by fun_prop)
    (show Measurable (fun x : ℝ => x^2) by fun_prop).aestronglyMeasurable]
  simp only [zero_sub,neg_sq]
  exact h.variance

theorem narrow_turn {ν : Measure ℝ} (h : Narrow ν 0.0102) :
    Narrow (Adjacent.turn ν 0) 0.011 := by
  have v := narrow_turn_tight h
  exact ⟨v.strip,v.zero,v.variance.trans (by norm_num)⟩

theorem scaled_incident (ht : T ∈ classical.canonical) (ha : a<p) (l : ℝ)
    (hb : b*Q₀ q = Outer.Debit.Source.mass classical a p) :
    rescaled (Adjacent.OneSided.LaterVerified.Restored.part classical T l (Ioc a p)) b (Q₀ q) = translate l (cell T a p) := by
  rw [rescaled,hb,Outer.Debit.Source.mass,part_rescale T l (part_middle classical ha) ht.1.sig,
    translate,cell,Measure.map_map (by fun_prop) ht.1.sig]
  rfl

theorem turn_twice (ht : T ∈ classical.canonical) (p q l : ℝ) :
    Adjacent.turn (Adjacent.turn (centered T p q) 0) (μ T p q-l) = Adjacent.OneSided.LaterVerified.Restored.part classical T l (Ioc p q) := by
  unfold Adjacent.turn centered Adjacent.OneSided.LaterVerified.Restored.part
  rw [Measure.map_map (by fun_prop) (by fun_prop),Measure.map_map
    (by fun_prop) (ht.1.sig.fun_sub measurable_const)]
  congr 1
  funext x
  simp only [Function.comp_apply,μ]
  ring

def F₀ (T : ℝ → ℝ) (a p q y : ℝ) :=
  pairSum (cell T a p+cell T p q) (cell T a p) (cell T p q) (y+μ T a p)/(0.08*Q₀ p)

theorem force_model (ht : T ∈ classical.canonical) (w : Window T a p) (v : Window T p q)
    (hg : μ T p q-μ T a p ∈ Icc (4.2:ℝ) 12.1) (hp : p ≤ 34.5) :
    F₀ T a p q = realForce (centered T a p)
      (Adjacent.turn (Adjacent.turn (centered T p q) 0) (μ T p q-μ T a p)) (priorRatio a p) (1-ratioQ p q) := by
  letI := w.probability ht
  letI := v.probability ht
  have h₀ : 0 < Q₀ p := Geo.tpos _ _
  have h₁ : priorRatio a p*Q₀ p = Outer.Debit.Source.mass classical a p := by
    rw [priorRatio,div_mul_cancel₀ _ h₀.ne',←mass_diff ht w.order,mass_cell ht]
  have h₂ : (1-ratioQ p q)*Q₀ p = Outer.Debit.Source.mass classical p q := by
    rw [←mass_cell ht,mass_diff ht v.order]
    change (1-Q₀ q/Q₀ p)*Q₀ p = Q₀ p-Q₀ q
    rw [sub_mul,one_mul,div_mul_cancel₀ _ h₀.ne']
  obtain ⟨h₃,h₄⟩ := signals_span
    (show μ T p q-μ T a p ∈ Icc (0:ℝ) 12.1 from ⟨by linarith only [hg.1],hg.2⟩)
    (w.narrow ht).limit (turn_limit (narrow_turn (v.narrow ht)) _)
  funext y
  have he := normalized_pair h₃ h₄ (coefficient_range w hp).1 (posterior_range v).1 h₀ y
  rw [turn_twice ht] at he
  have he' : centered T a p = Adjacent.OneSided.LaterVerified.Restored.part classical T (μ T a p) (Ioc a p) := rfl
  rw [he',scaled_incident ht w.order _ h₁,scaled_incident ht v.order _ h₂,
    ←translate_add] at he
  rw [turn_twice ht,he',←he,F₀]
  have hh := translate_pair (Φ:=cell T a p+cell T p q) (ρ:=cell T a p) (ξ:=cell T p q)
    (μ T a p) (y+μ T a p)
  rw [add_sub_cancel_right] at hh
  rw [hh]

theorem restricted_integral (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : LaterOnly classical T) (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    let g := μ T p q-μ T a p
    let F := F₀ T a p q
    |finiteMesh g F - ∫ y, F y| < 10^(-11:ℤ) ∧
    (∫ y in Iio (Adjacent.margin g), max (F y) 0) ≤ outsidePrice (1-ratioQ p q) g ∧
    (∫ y in Ioi (g-Adjacent.margin g), max (F y) 0) ≤ outsidePrice (priorRatio a p) g := by
  obtain ⟨w,v⟩ := pair ht h hc he hw ha hp hq hn hm
  letI := w.probability ht
  letI := v.probability ht
  have hg := (base_box ht h hc he hw ha hp hq hn hm).2.2.2
  obtain ⟨hb,hb'⟩ := coefficient_range w hw.2
  obtain ⟨hj,hj'⟩ := posterior_range v
  have hl := w.narrow ht
  have hl' : Narrow (centered T a p) 0.011 :=
    ⟨hl.strip,hl.zero,hl.variance.trans (by norm_num)⟩
  have hr := narrow_turn (v.narrow ht)
  rw [force_model ht w v hg hw.2]
  exact ⟨finite_trapezoid hb hj hb' hj' ⟨by linarith only [hg.1],hg.2⟩
      hl.limit (turn_limit hr _),
    positive_left hl' hr hb hj hg.1 hg.2,positive_right hl' hr hb hj hg.1 hg.2⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankCharge.lean
section
/-! The negative part of the signed incident force is dominated by
the estimated negative interaction charge, with both integrations
justified before the coefficient of the Gaussian tail is used. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
set_option maxRecDepth 50000
set_option maxHeartbeats 7200000
set_option Elab.async false
set_option autoImplicit false
variable {ρ ξ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure ξ]
variable {G y : ℝ} {f : ℝ → ℝ}

theorem interaction_fixed (τ ρ ξ : Measure ℝ) [IsFiniteMeasure ρ] [IsFiniteMeasure ξ] (y : ℝ) :
    Integrable (fun w : ℝ × ℝ => interaction τ w.1 w.2 y) (ρ.prod ξ) := by
  have he : (fun w : ℝ × ℝ => interaction τ w.1 w.2 y) = fun w =>
      (secondKernel y w.1*firstKernel y w.2-firstKernel y w.1*secondKernel y w.2)/density τ y := by
    funext w
    unfold interaction overlap Adjacent.poly firstKernel secondKernel
    ring
  rw [he]
  exact (((second_int ρ y).mul_prod (first_int ξ y)).sub
    ((first_int ρ y).mul_prod (second_int ξ y))).div_const _

theorem neg_le_charge (τ ρ ξ : Measure ℝ) [IsFiniteMeasure ρ] [IsFiniteMeasure ξ] (y : ℝ) :
    max (-pairSum τ ρ ξ y) 0 ≤ Adjacent.charge τ ρ ξ y := by
  let F := fun w : ℝ × ℝ => interaction τ w.1 w.2 y
  let P := fun w => max (-(F w)) 0
  have hi : Integrable F (ρ.prod ξ) := interaction_fixed τ ρ ξ y
  have hp : Integrable P (ρ.prod ξ) := hi.neg.sup (integrable_const 0)
  refine max_le ?_ (integral_nonneg fun _ => integral_nonneg fun _ => le_max_right ..)
  have hh := integral_mono hi.neg hp (show ∀ w, -F w ≤ P w from fun _ => le_max_left ..)
  change (∫ w, -F w ∂ρ.prod ξ) ≤ ∫ w, P w ∂ρ.prod ξ at hh
  rw [integral_neg,integral_prod_symm _ hi,integral_prod_symm _ hp] at hh
  exact hh

theorem full_negative (τ : Measure ℝ) (hl : ∀ y, density ρ y ≤ density τ y)
    (hr : ∀ y, density ξ y ≤ density τ y) (ho : ∀ y, 0 < density τ y)
    (hf : ∀ t, 0 ≤ f t) (hm : Measurable f) (hi : Integrable f noise)
    (h : ∀ y, ∀ᵐ v ∂ξ, ∀ᵐ u ∂ρ, -Adjacent.poly (y-u) (v-y) ≤ f (y-u)+f (v-y)) :
    (∫ y, max (-pairSum τ ρ ξ y) 0) ≤ (ρ.real univ+ξ.real univ)*(∫ s, f s ∂noise) := by
  obtain ⟨hj,he⟩ := V11.RMS.mirror hm hi
  obtain ⟨ha,hb,hc⟩ := gauge ρ hm hi
  obtain ⟨hd,hu,hv⟩ := gauge ξ (hm.comp measurable_neg) hj
  change (∫ y, gauged ξ (f ∘ Neg.neg) y) = ξ.real univ*(∫ z, f (-z) ∂noise) at hv
  rw [he] at hv
  rw [add_mul,←hc,←hv,←integral_add hb hu]
  apply integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _) (hb.add hu)
  filter_upwards [ha,hd] with y hy hy'
  refine (neg_le_charge τ ρ ξ y).trans ?_
  exact gauge_pair τ (hl y) (hr y) (ho y) hf (fun t => hf (-t)) hy hy' (by
    simpa only [Function.comp_apply,neg_sub] using h y)

theorem incident_negative (τ : Measure ℝ) (hl : ∀ y, density ρ y ≤ density τ y)
    (hr : ∀ y, density ξ y ≤ density τ y) (ho : ∀ y, 0 < density τ y)
    (hg : 4.2 ≤ G)
    (h : ∀ᵐ v ∂ξ, ∀ᵐ u ∂ρ, 4.2 ≤ v-u ∧ v-u ∈ Icc (G-1) (G+1)) :
    (∫ y, max (-pairSum τ ρ ξ y) 0)/0.08 ≤
      (G+1)*(ρ.real univ+ξ.real univ)/0.08*((G-1.26)+2/(G-1.26))*bell (G-1.26) := by
  let f := (Ici (G-1.26)).indicator (fun x => (G+1)*(1+x^2))
  have hp : 0 < G := by linarith
  have hf : ∀ t, 0 ≤ f t := indicator_nonneg (fun _ _ => by positivity)
  have hm : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Ici
  have hi : Integrable f noise :=
    (((integrable_const 1).add (noise_int 2)).const_mul _).indicator measurableSet_Ici
  have he (y : ℝ) : ∀ᵐ v ∂ξ, ∀ᵐ u ∂ρ, -Adjacent.poly (y-u) (v-y) ≤ f (y-u)+f (v-y) := by
    filter_upwards [h] with v hv
    filter_upwards [hv] with u hu
    apply price_max hf
    have hx : 4.2 ≤ y-u+(v-y) := by linarith only [hu.1]
    rcases lt_or_ge ((y-u)*(v-y)) 1 with hj|hj
    · obtain ⟨_,ha,hb⟩ := negative_local (G:=G) hx (by linarith only [hu.2.1])
        (by linarith only [hu.2.2]) hj
      unfold f
      rw [indicator_of_mem (mem_Ici.mpr ha)]
      exact (neg_le_abs _).trans hb
    have hs : 0 ≤ Adjacent.poly (y-u) (v-y) := mul_nonneg (by linarith only [hx]) (sub_nonneg.mpr hj)
    exact (neg_nonpos.mpr hs).trans (hf _)
  have hh := full_negative τ hl hr ho hf hm hi he
  unfold f at hh
  rw [integral_indicator measurableSet_Ici,integral_const_mul] at hh
  have hu := negative_tail (show 0 < G-1.26 by linarith)
  have hm' : 0 ≤ (ρ.real univ+ξ.real univ)*(G+1) :=
    mul_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) (by positivity)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith only [hh,mul_le_mul_of_nonneg_left hu hm']

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankSigned.lean
section
/-! E.17. Pointwise pressure error before dividing by the source tail.
The three missing pairs are charged only away from the middle interval
in the lower bound. The upper bound uses the full signed restriction. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open Real (exp)
set_option maxRecDepth 50000
set_option maxHeartbeats 7200000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q r u v m y g D : ℝ}
variable {Φ ρ ξ σ : Measure ℝ} [IsProbabilityMeasure Φ]
  [IsFiniteMeasure ρ] [IsFiniteMeasure ξ] [IsFiniteMeasure σ]

theorem first_add (ρ ξ : Measure ℝ) [IsFiniteMeasure ρ] [IsFiniteMeasure ξ] (y : ℝ) :
    deriv (density (ρ+ξ)) y = deriv (density ρ) y + deriv (density ξ) y := by
  rw [(first_deriv _ _).deriv,(first_deriv _ _).deriv,(first_deriv _ _).deriv,
    integral_add_measure (first_int ρ y) (first_int ξ y)]

theorem second_add (ρ ξ : Measure ℝ) [IsFiniteMeasure ρ] [IsFiniteMeasure ξ] (y : ℝ) :
    deriv (deriv (density (ρ+ξ))) y = deriv (deriv (density ρ)) y + deriv (deriv (density ξ)) y := by
  rw [(second_deriv _ _).deriv,(second_deriv _ _).deriv,(second_deriv _ _).deriv,
    integral_add_measure (second_int ρ y) (second_int ξ y)]

theorem sum_left (τ : Measure ℝ) (ρ σ ξ : Measure ℝ)
    [IsFiniteMeasure ρ] [IsFiniteMeasure σ] [IsFiniteMeasure ξ] (y : ℝ) :
    pairSum τ (ρ+σ) ξ y = pairSum τ ρ ξ y+pairSum τ σ ξ y := by
  unfold pairSum activity
  rw [wronskian,wronskian,wronskian,second_add,first_add]
  ring

theorem sum_right (τ : Measure ℝ) (ρ σ ξ : Measure ℝ)
    [IsFiniteMeasure ρ] [IsFiniteMeasure σ] [IsFiniteMeasure ξ] (y : ℝ) :
    pairSum τ ρ (σ+ξ) y = pairSum τ ρ σ y+pairSum τ ρ ξ y := by
  unfold pairSum activity
  rw [wronskian,wronskian,wronskian,second_add,first_add]
  ring

theorem reduced_bounds (h : ρ+ξ ≤ Φ) (hp : 0 < density (ρ+ξ) y) :
    let K := pairSum (ρ+ξ) ρ ξ y
    let A := pairSum Φ ρ ξ y
    let N := max (-K) 0
    (-N ≤ A ∧ A ≤ K+N) := by
  let k := density (ρ+ξ) y / density Φ y
  have hk : k ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos hp (density_pos Φ y)).le,(div_le_one (density_pos Φ y)).mpr
      (density_increasing h y)⟩
  have ha : pairSum Φ ρ ξ y = k * pairSum (ρ+ξ) ρ ξ y := by
    have ho := density_pos Φ y
    unfold pairSum activity k
    rw [wronskian,wronskian]
    field_simp
  dsimp only
  rw [ha]
  rcases le_total (pairSum (ρ+ξ) ρ ξ y) 0 with ht|ht
  · rw [max_eq_left (neg_nonneg.mpr ht)]
    constructor <;> linarith only [mul_nonpos_of_nonneg_of_nonpos hk.1 ht,
      mul_le_mul_of_nonpos_right hk.2 ht]
  rw [max_eq_right (neg_nonpos.mpr ht)]
  constructor <;> linarith only [mul_nonneg hk.1 ht,mul_le_mul_of_nonneg_right hk.2 ht]

theorem far_absolute (hs : ρ+ξ ≤ Φ) (hd : 8.4 ≤ D) (hq : 0 < q)
    (hl : ∀ᵐ u ∂ρ, u ≤ m-D/2) (hr : ∀ᵐ v ∂ξ, m+D/2 ≤ v) :
    (∫ y, |pairSum Φ ρ ξ y|)/(0.08*q) ≤
    8.84*Real.sqrt (ρ.real univ*ξ.real univ)/q*exp (-D^2/8)*farPolynomial (D+1) := by
  let C := Real.sqrt (ρ.real univ*ξ.real univ)
  obtain ⟨hi,he⟩ := far_integral hd
  have hm : Integrable (fun y => farDensity D (y-m)) := by
    simpa only [sub_eq_add_neg] using hi.comp_add_right (-m)
  have hh : (∫ y, |pairSum Φ ρ ξ y|) ≤ ∫ y, farDensity D (y-m)*(C/2) := by
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hm.mul_const _) ?_
    exact .of_forall fun y => by simpa only [Real.norm_eq_abs] using far_sum hs hd hl hr y
  rw [integral_mul_const,integral_sub_right_eq_self] at hh
  rw [div_le_iff₀ (by positivity)]
  refine hh.trans ?_
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have ht := mul_le_mul_of_nonneg_right he (show 0 ≤ 0.08*C by positivity)
  unfold C at *
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    ← mul_assoc _ _ q,mul_div_cancel_right₀ _ hq.ne']
  convert ht using 1 <;> norm_num <;> ring

theorem absolute_term (ht : T ∈ classical.canonical) (hρ : ρ ≤ west T p) (hξ : ξ ≤ east T p)
    (hd : 8.4 ≤ D) (hs : D ≤ v-u)
    (hl : ∀ᵐ x ∂ρ, x ≤ u) (hr : ∀ᵐ y ∂ξ, v ≤ y) :
    Integrable (fun y => |pairSum (law T) ρ ξ y|) ∧
    (∫ y, |pairSum (law T) ρ ξ y|)/(0.08*Q₀ p) ≤ omitted ρ ξ p D := by
  letI : IsProbabilityMeasure (law T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hμ : ρ+ξ ≤ law T := (add_le_add hρ hξ).trans_eq (split_signals (canonical_policy ht) p).symm
  have hl' : ∀ᵐ x ∂ρ, x ≤ (u+v)/2-D/2 := by
    filter_upwards [hl] with x hx
    linarith only [hx,hs]
  have hr' : ∀ᵐ y ∂ξ, (u+v)/2+D/2 ≤ y := by
    filter_upwards [hr] with y hy
    linarith only [hy,hs]
  have hp : 0 < Q₀ p := Geo.tpos _ _
  exact ⟨(energy_pair (hρ.trans (controlled ht p).1) (hξ.trans (controlled ht p).2)).1.abs,
    far_absolute hμ hd hp hl' hr'⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankContrast.lean
section
/-! E.17 signed pressure. Change coordinates to the incident left
mean, and bound the contributions that lie outside the middle interval. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open V13.Discrete
set_option maxRecDepth 50000
set_option maxHeartbeats 7200000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q r u v m y g D x z : ℝ}
variable {F A K : ℝ → ℝ}

def signed (T : ℝ → ℝ) (p l y : ℝ) :=
  pairSum (law T) (west T p) (east T p) (y+l)/(0.08*Q₀ p)

theorem signed_int (ht : T ∈ classical.canonical) (p l : ℝ) :
    Integrable (signed T p l) ∧ (∫ y, signed T p l y) = averageForce classical T p := by
  letI : IsProbabilityMeasure (law T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  obtain ⟨hi,he⟩ := energy_pair (controlled ht p).1 (controlled ht p).2
  refine ⟨(hi.comp_add_right l).div_const _,?_⟩
  unfold signed
  rw [integral_div,integral_add_right_eq_self,←he]
  unfold Adjacent.energy law west east Q₀
  rw [Adjacent.force (canonical_policy ht) (by norm_num [classical]),one_div,div_eq_inv_mul]

theorem restricted_int (ht : T ∈ classical.canonical) (w : Window T a p) (v : Window T p q)
    (hg : μ T p q-μ T a p ∈ Icc (4.2:ℝ) 12.1) (hp : p ≤ 34.5) :
    Integrable (F₀ T a p q) := by
  letI := w.probability ht
  letI := v.probability ht
  obtain ⟨h₁,h₂⟩ := signals_span
    (show μ T p q-μ T a p ∈ Icc (0:ℝ) 12.1 from ⟨by linarith only [hg.1],hg.2⟩)
    (w.narrow ht).limit (turn_limit (narrow_turn (v.narrow ht)) _)
  obtain ⟨hj,hj'⟩ := posterior_range v
  have hB := force_band h₁ h₂ (coefficient_range w hp).1 hj hj'
  have hi := (hB.bound 0 (base_line hB)).1
  rw [force_model ht w v hg hp]
  simp only [Complex.ofReal_zero,zero_mul,add_zero,force_real h₁ h₂] at hi
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
    Complex.reCLM.integrable_comp hi

theorem signed_leak (hf : Integrable F) (ha : Integrable A) (hk : Integrable K)
    (h₀ : ∀ y, 0 ≤ K y)
    (h₁ : ∀ y, -(max (-F y) 0)-K y ≤ A y ∧ A y ≤ F y + max (-F y) 0 + K y)
    (h₂ : ∀ y ∈ Icc x z, F y ≤ A y) :
    (∫ y, F y) - (∫ y, max (-F y) 0) - (∫ y, K y) -
      (∫ y in Iio x, max (F y) 0) - (∫ y in Ioi z, max (F y) 0) ≤ (∫ y, A y) ∧
    (∫ y, A y) ≤ (∫ y, F y)+(∫ y, max (-F y) 0)+(∫ y, K y) := by
  let f := fun y => max (F y) 0
  let l := (Iio x).indicator f
  let u := (Ioi z).indicator f
  let n := fun y => max (-F y) 0
  have hn : Integrable n := hf.neg.sup (integrable_zero ..)
  have hi : Integrable f := hf.sup (integrable_zero ..)
  have hl : Integrable l := hi.indicator measurableSet_Iio
  have hu : Integrable u := hi.indicator measurableSet_Ioi
  have hf' (y : ℝ) : 0 ≤ f y := le_max_right ..
  have hn' (y : ℝ) : 0 ≤ n y := le_max_right ..
  have hl' (y : ℝ) : 0 ≤ l y := indicator_nonneg (fun _ _ => hf' _) _
  have hu' (y : ℝ) : 0 ≤ u y := indicator_nonneg (fun _ _ => hf' _) _
  have hy (y : ℝ) : F y-n y-K y-l y-u y ≤ A y := by
    rcases lt_or_ge y x with h|h
    · have ht : F y ≤ l y := by
        unfold l
        rw [indicator_of_mem (mem_Iio.mpr h)]
        exact le_max_left ..
      linarith only [ht,hu' y,(h₁ y).1]
    rcases lt_or_ge z y with h'|h'
    · have ht : F y ≤ u y := by
        unfold u
        rw [indicator_of_mem (mem_Ioi.mpr h')]
        exact le_max_left ..
      linarith only [ht,hl' y,(h₁ y).1]
    linarith only [h₂ y ⟨h,h'⟩,h₀ y,hn' y,hl' y,hu' y]
  have hw := integral_mono ((((hf.sub hn).sub hk).sub hl).sub hu) ha hy
  have hv := integral_mono ha ((hf.add hn).add hk) (fun y => (h₁ y).2)
  rw [integral_sub' (((hf.sub hn).sub hk).sub hl) hu,integral_sub' ((hf.sub hn).sub hk) hl,
    integral_sub' (hf.sub hn) hk,integral_sub' hf hn] at hw
  rw [integral_add' (hf.add hn) hk,integral_add' hf hn] at hv
  unfold l u at hw
  rw [integral_indicator measurableSet_Iio,integral_indicator measurableSet_Ioi] at hw
  exact ⟨hw,hv⟩

theorem signed_middle (ht : T ∈ classical.canonical) (w : Window T a p) (v : Window T p q) :
    let g := μ T p q-μ T a p
    ∀ y ∈ Icc (margin g) (g-margin g),
      F₀ T a p q y ≤ signed T p (μ T a p) y := by
  intro g y hy
  have h₁ : margin (μ T p q-μ T a p) ≤ y+μ T a p-μ T a p := by
    rw [add_sub_cancel_right]
    exact hy.1
  have h₂ : margin (μ T p q-μ T a p) ≤ μ T p q-(y+μ T a p) := by
    change margin g ≤ _
    dsimp [g] at *
    linarith only [hy.2]
  exact div_le_div_of_nonneg_right (actual_middle ht w v h₁ h₂)
    (mul_pos (by norm_num) (Geo.tpos classical p)).le

theorem scaled_negative (k : ℝ) (hk : 0 < k) (u : ℝ) :
    max (-(u/k)) 0 = max (-u) 0 / k := by
  rw [←neg_div]
  rcases le_total 0 (-u) with h|h
  · rw [max_eq_left h,max_eq_left (div_nonneg h hk.le)]
  rw [max_eq_right h,max_eq_right (div_nonpos_of_nonpos_of_nonneg h hk.le),zero_div]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankPressure.lean
section
/-! E.17. Two signed estimates with explicit signed trapezoid error,
the three remote errors, two observation tails and the negative charge. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 50000
set_option maxHeartbeats 11200000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q r u v m y g D x z ℓ : ℝ}

def chargePrice (g b j : ℝ) := (g+1)*(b+j)/0.08*((g-1.26)+2/(g-1.26))*bell (g-1.26)

def remotePrice (T : ℝ → ℝ) (b a p q ℓ r : ℝ) :=
  let g := μ T p q-μ T a p
  let Dₗ := separation g ℓ
  let Dᵣ := separation g r
  omitted (cell T b a) (east T p) p Dₗ + omitted (west T b) (east T p) p (Dₗ+4.2) +
    omitted (cell T a p) (east T q) p Dᵣ

def external (T : ℝ → ℝ) (b a p q y : ℝ) :=
  (|pairSum (law T) (cell T b a) (east T p) y| +
   |pairSum (law T) (west T b) (east T p) y| +
   |pairSum (law T) (cell T a p) (east T q) y|)/(0.08*Q₀ p)

theorem external_nonneg (T : ℝ → ℝ) (b a p q y : ℝ) : 0 ≤ external T b a p q y := by
  unfold external
  exact div_nonneg (by positivity) (mul_pos (by norm_num) (Geo.tpos classical p)).le

theorem external_int (ht : T ∈ classical.canonical) (w : Window T a p) (z : Window T p q)
    (hba : b < a) (hb : 4.2 ≤ T b-leftSignal T b) (ha : 4.2 ≤ T a-leftSignal T a)
    (hl : ℓ-0.5 ≤ μ T a p-leftSignal T a) (hr : r-0.5 ≤ T q-μ T p q) :
    Integrable (external T b a p q) ∧
    (∫ y, external T b a p q y) ≤ remotePrice T b a p q ℓ r := by
  let Dₗ := separation (μ T p q-μ T a p) ℓ
  let Dᵣ := separation (μ T p q-μ T a p) r
  have h₁ : 8.4 ≤ Dₗ := le_max_left ..
  have h₂ : 8.4 ≤ Dᵣ := le_max_left ..
  have h₃ := west_distance w z ha hl
  have h₄ := east_distance w z hr
  have h₅ : T b ≤ leftSignal T a := by
    apply le_csSup _ (mem_image_of_mem T (show b ∈ Iio a from hba))
    refine ⟨T a,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ordered_policy ht (le_of_lt hx)
  have h₆ : Dₗ+4.2 ≤ T p-leftSignal T b := cross_range h₃ (by linarith only [h₅,hb])
  have e₁ := absolute_term ht ((cell_upper ht hba).trans (below_left ht w.order))
    le_rfl h₁ h₃ (ae_mono (cell_upper ht hba) (west_limit ht a)) (east_limit ht p)
  have e₂ := absolute_term ht (below_left ht (hba.trans w.order)) le_rfl
    (by linarith only [h₁]) h₆ (west_limit ht b) (east_limit ht p)
  have e₃ := absolute_term ht (cell_upper ht w.order) (above_right ht z.order) h₂ h₄
    (ae_mono (cell_upper ht w.order) (west_limit ht p)) (east_limit ht q)
  refine ⟨((e₁.1.add e₂.1).add e₃.1).div_const _,?_⟩
  unfold external
  have e₀ : Integrable (fun y => |pairSum (law T) (cell T b a) (east T p) y| +
      |pairSum (law T) (west T b) (east T p) y|) := e₁.1.add e₂.1
  rw [integral_div,integral_add e₀ e₃.1,integral_add e₁.1 e₂.1,add_div,add_div]
  exact add_le_add (add_le_add e₁.2 e₂.2) e₃.2

theorem negative_signed_bound (ht : T ∈ classical.canonical) (w : Window T a p) (v : Window T p q) :
    let g := μ T p q-μ T a p
    let h := g-1.26
    let ρ := cell T a p
    let ξ := cell T p q
    (∫ y, max (-pairSum (ρ+ξ) ρ ξ y) 0)/0.08/Q₀ p ≤
      (g+1)*(priorRatio a p+(1-ratioQ p q))/0.08*(h+2/h)*bell h := by
  let g := μ T p q-μ T a p
  let ρ := cell T a p
  let ξ := cell T p q
  have h₀ : 0 < ρ.real univ := by
    rw [mass_cell ht]
    exact Outer.Debit.Source.pos _ w.order
  have hl : ρ ≤ ρ+ξ := le_add_of_nonneg_right bot_le
  have hr : ξ ≤ ρ+ξ := le_add_of_nonneg_left bot_le
  have h₁ (y : ℝ) : 0 < density (ρ+ξ) y :=
    (density_nonempty h₀ y).trans_le (density_increasing hl y)
  have h₂ : ∀ᵐ y ∂ξ, ∀ᵐ x ∂ρ, 4.2 ≤ y-x ∧ y-x ∈ Icc (g-1) (g+1) := by
    filter_upwards [ae_mono (cell_lower ht v.order) (east_limit ht p),
      ae_mono (cell_upper ht v.order) (west_limit ht q)] with y hy hy'
    filter_upwards [ae_mono (cell_lower ht w.order) (east_limit ht a),
      ae_mono (cell_upper ht w.order) (west_limit ht p)] with x hx hx'
    unfold g
    exact ⟨by linarith only [hy,hx',w.jump],
      by linarith only [hy,hx',v.deviation.1,w.deviation.2],
      by linarith only [hy',hx,v.deviation.2,w.deviation.1]⟩
  have hp : 0 < Q₀ p := Geo.tpos _ _
  have h₃ : 4.2 ≤ g := (jump_gap w v).le
  have h₄ := incident_negative (ρ+ξ) (density_increasing hl) (density_increasing hr) h₁ h₃ h₂
  refine (div_le_div_of_nonneg_right h₄ hp.le).trans (le_of_eq ?_)
  have h₅ : ρ.real univ+ξ.real univ = Q₀ p*(priorRatio a p+(1-ratioQ p q)) := by
    rw [mass_diff ht w.order,mass_diff ht v.order]
    change Q₀ a-Q₀ p+(Q₀ p-Q₀ q) = Q₀ p*((Q₀ a-Q₀ p)/Q₀ p+(1-Q₀ q/Q₀ p))
    field_simp
  rw [h₅]
  field_simp
  ring

theorem negative_integral (ht : T ∈ classical.canonical) (w : Window T a p) (v : Window T p q) :
    (∫ y, max (-F₀ T a p q y) 0) ≤ chargePrice (μ T p q-μ T a p) (priorRatio a p) (1-ratioQ p q) := by
  have hh := negative_signed_bound ht w v
  have h₀ : 0 < 0.08*Q₀ p := mul_pos (by norm_num) (Geo.tpos classical p)
  unfold F₀
  simp_rw [scaled_negative _ h₀]
  rw [integral_div,integral_add_right_eq_self
    (fun x => max (-pairSum (cell T a p+cell T p q) (cell T a p) (cell T p q) x) 0) (μ T a p),
    ← div_div]
  exact hh

theorem point_contrast (ht : T ∈ classical.canonical) (hba : b<a) (w : Window T a p)
    (v : Window T p q) (y : ℝ) :
    let F := F₀ T a p q y
    let A := signed T p (μ T a p) y
    let K := external T b a p q (y+μ T a p)
    (-max (-F) 0-K ≤ A ∧ A ≤ F+max (-F) 0+K) := by
  let t := y+μ T a p
  letI : IsProbabilityMeasure (law T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have h₀ : 0 < 0.08*Q₀ p := mul_pos (by norm_num) (Geo.tpos classical p)
  have h₁ : cell T a p + cell T p q ≤ law T :=
    (add_le_add (cell_upper ht w.order) (cell_lower ht v.order)).trans_eq
      (split_signals (canonical_policy ht) p).symm
  have h₂ : 0 < (cell T a p).real univ := by
    rw [mass_cell ht]
    exact Outer.Debit.Source.pos _ w.order
  have h₃ : 0 < density (cell T a p + cell T p q) t :=
    (density_nonempty h₂ t).trans_le (density_increasing (le_add_of_nonneg_right bot_le) t)
  obtain ⟨hl,hr⟩ := reduced_bounds h₁ h₃
  have he : pairSum (law T) (west T p) (east T p) t =
      pairSum (law T) (west T b) (east T p) t +
      pairSum (law T) (cell T b a) (east T p) t +
      (pairSum (law T) (cell T a p) (cell T p q) t +
      pairSum (law T) (cell T a p) (east T q) t) := by
    rw [west_split ht w.order,sum_left,west_split ht hba,sum_left]
    congr 1
    rw [east_split ht v.order,sum_right]
  have hl₁ := le_abs_self (pairSum (law T) (west T b) (east T p) t)
  have hl₂ := le_abs_self (pairSum (law T) (cell T b a) (east T p) t)
  have hl₃ := le_abs_self (pairSum (law T) (cell T a p) (east T q) t)
  have hr₁ := neg_le_abs (pairSum (law T) (west T b) (east T p) t)
  have hr₂ := neg_le_abs (pairSum (law T) (cell T b a) (east T p) t)
  have hr₃ := neg_le_abs (pairSum (law T) (cell T a p) (east T q) t)
  dsimp only [F₀,signed,external]
  rw [scaled_negative _ h₀,←neg_div,←sub_div,←add_div,←add_div,
    div_le_div_iff_of_pos_right h₀,div_le_div_iff_of_pos_right h₀]
  constructor <;> linarith only [he,hl,hr,hl₁,hl₂,hl₃,hr₁,hr₂,hr₃]

theorem pressure (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : LaterOnly classical T) (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hba : b < a) (hb : 4.2 ≤ T b-leftSignal T b) (hₐ : 4.2 ≤ T a-leftSignal T a)
    (hl : ℓ-0.5 ≤ μ T a p-leftSignal T a) (hr : r-0.5 ≤ T q-μ T p q) :
    let g := μ T p q-μ T a p
    let B := priorRatio a p
    let j := 1-ratioQ p q
    let H := finiteMesh g (F₀ T a p q)
    let U := chargePrice g B j + remotePrice T b a p q ℓ r + 10^(-11:ℤ)
    averageForce classical T p ∈ Icc (H-U-outsidePrice j g-outsidePrice B g) (H+U) := by
  obtain ⟨w,v⟩ := pair ht h hc he hw ha hp hq hn hm
  have hg := (base_box ht h hc he hw ha hp hq hn hm).2.2.2
  obtain ⟨h₁,h₂,h₃⟩ := restricted_integral ht h hc he hw ha hp hq hn hm
  obtain ⟨hl₀,hr₀⟩ := abs_lt.mp h₁
  have h₄ := negative_integral ht w v
  obtain ⟨hk,h₅⟩ := external_int ht w v hba hb hₐ hl hr
  obtain ⟨hi,h₆⟩ := signed_int ht p (μ T a p)
  have h₇ := restricted_int ht w v hg hw.2
  have h₈ := signed_leak h₇ hi (hk.comp_add_right (μ T a p))
    (fun _ => external_nonneg _ _ _ _ _ _) (point_contrast ht hba w v) (signed_middle ht w v)
  rw [h₆,integral_add_right_eq_self (external T b a p q) (μ T a p)] at h₈
  dsimp only
  constructor <;> linarith only [hl₀,hr₀,h₂,h₃,h₄,h₅,h₈.1,h₈.2]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankRays.lean
section
/-! E.17. Auxiliary conditions in the pressure estimate follow from
the same windows on both rays. At p>21 no bound on the next mean is
used, so the last cut may lie outside the slope interval. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 50000
set_option maxHeartbeats 11200000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c d p q : ℝ}

theorem reflected_window (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hu : c ≤ 0) (hv : -d ≤ 34.5) (hj : c ∈ jumps T) (hk : d ∈ jumps T)
    (hn : MatrixProof.Next T c d) :
    Window (sideLaw false T) (-d) (-c) := by
  obtain ⟨hw,hr⟩ := side_valid ht false
  have hj' : -c ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hw hr,neg_neg]
  have hk' : -d ∈ jumps (sideLaw false T) := by
    rwa [jump_reflect ht hw hr,neg_neg]
  have hn' : MatrixProof.Next (sideLaw false T) (-d) (-c) := by
    refine ⟨neg_lt_neg hn.1,?_⟩
    intro z hz h
    exact hn.2 (-z) ⟨by linarith only [hz.2],by linarith only [hz.1]⟩
      ((jump_reflect ht hw hr z).mp h)
  exact located hw (ho _ hw).1 (hc _ hw) (he _ hw) (neg_nonneg.mpr hu) hv hk' hj' hn'

theorem ray_jump (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hu : c ≤ 34.5) (hv : -d ≤ 34.5) (hj : c ∈ jumps T) (hk : d ∈ jumps T)
    (hn : MatrixProof.Next T c d) :
    4.2 < T c-leftSignal T c := by
  rcases le_total 0 c with hz|hz
  · obtain ⟨hj',hn'⟩ := leftN_spec ht c
    exact (located ht (ho T ht).1 (hc T ht) (he T ht) hz (hn'.1.le.trans hu) hj' hj hn').jump
  obtain ⟨hw,hr⟩ := side_valid ht false
  have hh := (reflected_window ht ho hc he hz hv hj hk hn).jump
  rw [reflected_left ht hw hr,reflected_value ht hw hr,neg_neg] at hh
  linarith only [hh]

theorem preceding_support (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hu : a ≤ 34.5) (hv : -a ≤ 34.5) (hj : b ∈ jumps T) (hk : a ∈ jumps T)
    (hn : MatrixProof.Next T b a) :
    leftSignal T a-μ T b a ≤ 0.5 := by
  rcases le_total 0 a with hz|hz
  · exact (located ht (ho T ht).1 (hc T ht) (he T ht) hz
      (hn.1.le.trans hu) hj hk hn).deviation.2
  have w := reflected_window ht ho hc he (hn.1.le.trans hz) hv hj hk hn
  obtain ⟨hw,hr⟩ := side_valid ht false
  have hh := w.mean_limits.2.2
  rw [reflected_left ht hw hr,reflected_value ht hw hr,neg_neg,neg_neg] at hh
  have hl : T b ≤ μ T b a := by
    refine Outer.mean_lower hn.1 (integrable_policy (canonical_policy ht)).integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact ordered_policy ht hx.1.le
  linarith only [hl,hh,w.width]

def rightGap (ht : T ∈ classical.canonical) (p q : ℝ) : ℝ :=
  if p ≤ 21 then μ T q (rightN ht q)-μ T p q else 0

theorem following_support (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hm : MatrixProof.Next T p q) :
    rightGap ht p q-0.5 ≤ T q-μ T p q := by
  have v := located ht (ho _ ht).1 (hc _ ht) (he _ ht) (hw.1.trans hm.1.le) hw.2 hp hq hm
  unfold rightGap
  split_ifs with h
  · obtain ⟨hj,hn⟩ := rightN_spec ht q
    have w := located ht (ho _ ht).1 (hc _ ht) (he _ ht)
      (hw.1.trans (hm.1.trans hn.1).le) (by linarith only [h,v.width]) hq hj hn
    linarith only [w.deviation.1]
  have hh : μ T p q ≤ leftSignal T q := v.mean_limits.2.1
  linarith only [hh,v.jump]

theorem physical_pressure (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    let b := leftN ht a
    let g := μ T p q-μ T a p
    let ℓ := μ T a p-μ T b a
    let r := rightGap ht p q
    let B := priorRatio a p
    let j := 1-ratioQ p q
    let H := finiteMesh g (F₀ T a p q)
    let U := chargePrice g B j + remotePrice T b a p q ℓ r + 10^(-11:ℤ)
    averageForce classical T p ∈ Icc (H-U-outsidePrice j g-outsidePrice B g) (H+U) := by
  have w := (pair ht (ho T ht).1 (hc T ht) (he T ht) hw ha hp hq hn hm).1
  obtain ⟨hb,hba⟩ := leftN_spec ht a
  have hu := hn.1.le.trans hw.2
  have hv : -a ≤ 34.5 := by linarith only [hw.1,w.width]
  have hb' := ray_jump ht ho hc he (hba.1.le.trans hu) hv hb ha hba
  have ha' := ray_jump ht ho hc he hu (by linarith only [hw.1]) ha hp hn
  have hl := preceding_support ht ho hc he hu hv hb ha hba
  have hr := following_support ht ho hc he hw hp hq hm
  exact pressure ht (ho T ht).1 (hc T ht) (he T ht) hw ha hp hq hn hm
    hba.1 hb'.le ha'.le (by linarith only [hl]) hr

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankTieBound.lean
section
/-! A first test for the cut offset before evaluating any integral. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Packet PacketEstimate
open Saving.Near Adjacent Adjacent.OneSided Geo.OuterTrial.FineGate
set_option maxHeartbeats 5500000
set_option maxRecDepth 45000
set_option autoImplicit false
set_option Elab.async false
variable {T : ℝ → ℝ} {a p q d D : ℝ}

theorem test_offsets (ht : T ∈ classical.canonical)
    (w : Window T a p) (v : Window T p q)
    (hl : cheap T a p) (hr : cheap T p q)
    (hd : μ T p q-T p ≤ d) (hD : D ≤ T p-leftSignal T p) (hp : 0 < D) :
    μ T p q-p-(p-μ T a p) < 7.075/D+d ∧
    p-μ T a p-(μ T p q-p) < 7.075/D+0.5 := by
  have h₁ := Outer.minimum_achieved (piece_opt ht p (right_mem_Icc.mpr w.order.le))
  have h₂ := Outer.minimum_achieved (piece_opt ht p (left_mem_Icc.mpr v.order.le))
  have h₃ := hl p (right_mem_Icc.mpr w.order.le)
  have h₄ := hr p (left_mem_Icc.mpr v.order.le)
  rw [piece_right] at h₁ h₃
  rw [piece_inner v.order] at h₂ h₄
  have hh := h₁.symm.trans h₂
  rw [row,row,show classical.k^2=0.04 by norm_num [classical]] at hh
  let z := 2*p-leftSignal T p-T p
  have hi : |z| *(T p-leftSignal T p) < 7.075 := by
    rcases le_total 0 z with hz|hz
    · rw [abs_of_nonneg hz]
      unfold z
      linarith only [hh,h₄,R_nn (classical.fit T) (leftSignal T p)]
    rw [abs_of_nonpos hz]
    unfold z
    linarith only [hh,h₃,R_nn (classical.fit T) (T p)]
  have hb := abs_lt.mp ((lt_div_iff₀ hp).mpr
    ((mul_le_mul_of_nonneg_left hD (abs_nonneg z)).trans_lt hi))
  unfold z at hb
  have h₅ : μ T a p ≤ leftSignal T p := w.mean_limits.2.1
  have h₆ : T p ≤ μ T p q := v.mean_limits.1
  exact ⟨by linarith only [hb.1,h₅,hd],
    by linarith only [hb.2,h₆,w.deviation.2]⟩

theorem test_late (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : LaterOnly classical T) (hw : p ∈ Icc (6.45:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    let g := μ T p q-μ T a p
    let D := max (if 15.5 ≤ p then 4.6 else 4.2) (g-0.61)
    let off := p-(μ T p q+μ T a p)/2
    (-(7.075/D+0.11)/2 < off ∧ off < (7.075/D+0.5)/2) := by
  have hx : 0 ≤ p := by linarith only [hw.1]
  obtain ⟨w,v⟩ := pair ht h hc he ⟨hx,hw.2⟩ ha hp hq hn hm
  have h₀ := quantitative ht h hc he hx (hn.1.le.trans hw.2) ha hp hn
  have h₁ := quantitative ht h hc he (hx.trans hm.1.le) hw.2 hp hq hm
  have hd := v.tight_mean hw.1
  let D := max (if 15.5 ≤ p then 4.6 else 4.2) (μ T p q-μ T a p-0.61)
  have hD : D ≤ T p-leftSignal T p := by
    refine max_le ?_ (by linarith only [w.deviation.2,hd])
    split_ifs with hu
    · exact (h₀.2 hu).2.le
    exact w.jump.le
  have hu : 0 < D := lt_of_lt_of_le (by split_ifs <;> norm_num) (le_max_left _ _)
  obtain ⟨hl,hr⟩ := test_offsets ht w v h₀.1 h₁.1 hd.le hD hu
  dsimp only
  unfold D at hl hr
  constructor <;> linarith only [hl,hr]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankSourceBox.lean
section
/-! Upper and lower source prices for the first global elimination.
Only the second succeeding cut is needed when the current cut is ≤ 21. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Local Local.Low Packet PacketEstimate
open Saving.Near Adjacent Adjacent.OneSided Geo.OuterTrial.FineGate
set_option maxRecDepth 50000
set_option maxHeartbeats 6500000
set_option autoImplicit false
set_option Elab.async false
variable {T : ℝ → ℝ} {p a b q r ℓ : ℝ}

def sourceMax (p q r : ℝ) :=
  if p ≤ 21 then 12.1+ratioQ q r*20.61 else 20.61

theorem source_box (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : LaterOnly classical T)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (hp : p ∈ jumps T) (hq : q ∈ jumps T) (hr : r ∈ jumps T)
    (hn : MatrixProof.Next T p q) (hm : MatrixProof.Next T q r) :
    let dr := μ T p q-p
    averageForce classical T p ∈ Icc (dr-τ p+ratioQ p q*3.95)
      (dr-τ p+ratioQ p q*sourceMax p q r) := by
  have hv := hw.1.trans hn.1.le
  have w := located ht h hc he hv hw.2 hp hq hn
  have hu : 0 ≤ ratioQ p q := (ratio_window classical hn.1.le).1.le
  dsimp only [sourceMax]
  split_ifs with h₀
  · have hq' : q ≤ 34.5 := by linarith only [w.width,h₀]
    have v := located ht h hc he (hv.trans hm.1.le) hq' hq hr hm
    obtain ⟨k,hk,hh⟩ := second_expansion ht w v hw.1
    have hg : μ T q r-μ T p q ∈ Icc (4.2:ℝ) 12.1 :=
      (base_box ht h hc he ⟨hv,hq'⟩ hp hq hr hn hm).2.2.2
    have hd := v.tight_left (by linarith only [w.growth,v.growth,hw.1])
    have hj : 0 ≤ ratioQ q r := (ratio_window classical hm.1.le).1.le
    rw [hh]
    refine ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hu),
      add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hu)⟩
    · exact le_add_of_le_of_nonneg (by linarith only [hg.1])
        (mul_nonneg hj (by linarith only [hd.1,hk.1]))
    exact add_le_add hg.2 (mul_le_mul_of_nonneg_left (by linarith only [hd.2,hk.2]) hj)
  have hq' : 8.4 ≤ q := by linarith only [h₀,hn.1]
  obtain ⟨k,hk,hh⟩ := first_expansion ht w hq'
  have hd := w.tight_left hq'
  rw [hh]
  exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hd.1,hk.1]) hu),
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hd.2,hk.2]) hu)⟩

theorem right_box (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : LaterOnly classical T)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    μ T p q-p ≤ 5.96 ∧ (25 ≤ p → 2.5 ≤ μ T p q-p) := by
  obtain ⟨w,v⟩ := pair ht h hc he hw ha hp hq hn hm
  constructor
  · rcases le_total 8.4 p with h'|h'
    · exact (w.tight_right v h').2
    exact (early_right ht v h hc ⟨hw.1,h'⟩ hp hq hm).2.trans (by norm_num)
  intro hv
  have hh : T p ≤ μ T p q := v.mean_limits.1
  exact ((w.late (by linarith only [hv])).2.1 hv).trans (sub_le_sub_right hh p)

theorem jump_box (ht : T ∈ classical.canonical)
    (h : Passage classical T) (hc : MainAndOuter (R (classical.fit T)) T)
    (he : LaterOnly classical T)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    let g := μ T p q-μ T a p
    max (if 15.5 ≤ p then 4.6 else 4.2) (g - if 6.45 ≤ p then 0.61 else 1)
      ≤ T p-leftSignal T p := by
  obtain ⟨w,v⟩ := pair ht h hc he hw ha hp hq hn hm
  dsimp only
  refine max_le ?_ ?_
  · split_ifs with h₀
    · exact ((quantitative ht h hc he hw.1 (hn.1.le.trans hw.2) ha hp hn).2 h₀).2.le
    exact w.jump.le
  split_ifs with h₀
  · linarith only [v.tight_mean h₀,w.deviation.2]
  linarith only [v.deviation.1,w.deviation.2]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankDebit.lean
section
/-! Negative charge with a certified lower bound D for the actual jump. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
set_option maxRecDepth 50000
set_option maxHeartbeats 7200000
set_option Elab.async false
set_option autoImplicit false
variable {ρ ξ : Measure ℝ} [IsFiniteMeasure ρ] [IsFiniteMeasure ξ]
variable {G y r D : ℝ} {f : ℝ → ℝ}

theorem debit_incident (τ : Measure ℝ) (hl : ∀ y, density ρ y ≤ density τ y)
    (hr : ∀ y, density ξ y ≤ density τ y) (ho : ∀ y, 0 < density τ y)
    (hg : 4.2 ≤ G) (hd : 4.2 ≤ D)
    (h : ∀ᵐ v ∂ξ, ∀ᵐ u ∂ρ, D ≤ v-u ∧ v-u ∈ Icc (G-1) (G+1)) :
    (∫ y, max (-pairSum τ ρ ξ y) 0)/0.08 ≤
      (G+1)*(ρ.real univ+ξ.real univ)/0.08*((D-0.26)+2/(D-0.26))*bell (D-0.26) := by
  let f := (Ici (D-0.26)).indicator (fun x => (G+1)*(1+x^2))
  have hp : 0 < G := by linarith
  have hf : ∀ t, 0 ≤ f t := indicator_nonneg (fun _ _ => by positivity)
  have hm : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Ici
  have hi : Integrable f noise :=
    (((integrable_const 1).add (noise_int 2)).const_mul _).indicator measurableSet_Ici
  have he (y : ℝ) : ∀ᵐ v ∂ξ, ∀ᵐ u ∂ρ, -Adjacent.poly (y-u) (v-y) ≤ f (y-u)+f (v-y) := by
    filter_upwards [h] with v hv
    filter_upwards [hv] with u hu
    apply price_max hf
    have hx : 4.2 ≤ y-u+(v-y) := by linarith only [hu.1,hd]
    rcases lt_or_ge ((y-u)*(v-y)) 1 with hj|hj
    · obtain ⟨ht,_,hb⟩ := negative_local (G:=G) hx (by linarith only [hu.2.1])
        (by linarith only [hu.2.2]) hj
      have ha : D-0.26 ≤ max (y-u) (v-y) := by
        linarith only [ht,hu.1,min_add_max (y-u) (v-y)]
      unfold f
      rw [indicator_of_mem (mem_Ici.mpr ha)]
      exact (neg_le_abs _).trans hb
    have hs : 0 ≤ Adjacent.poly (y-u) (v-y) := mul_nonneg (by linarith only [hx]) (sub_nonneg.mpr hj)
    exact (neg_nonpos.mpr hs).trans (hf _)
  have hh := full_negative τ hl hr ho hf hm hi he
  unfold f at hh
  rw [integral_indicator measurableSet_Ici,integral_const_mul] at hh
  have hu := negative_tail (show 0 < D-0.26 by linarith)
  have hm' : 0 ≤ (ρ.real univ+ξ.real univ)*(G+1) :=
    mul_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) (by positivity)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith only [hh,mul_le_mul_of_nonneg_left hu hm']

variable {α β : Measure ℝ} [IsFiniteMeasure α] [IsFiniteMeasure β]
variable {g : ℝ → ℝ}

theorem weighted_pair (τ : Measure ℝ)
    (ho : 0 < density τ y)
    (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t)
    (hi : Integrable (fun u => f (y-u)*gaussianPDFReal u 1 y) ρ)
    (hj : Integrable (fun v => g (y-v)*gaussianPDFReal v 1 y) ξ)
    (h : ∀ᵐ v ∂ξ, ∀ᵐ u ∂ρ, -Adjacent.poly (y-u) (v-y) ≤ f (y-u)+g (y-v)) :
    Adjacent.charge τ ρ ξ y ≤ (gauged ρ f y*density ξ y+density ρ y*gauged ξ g y)/density τ y := by
  let p := density τ y
  have hp : 0 < p := ho
  have hc : Integrable (fun v => (gauged ρ f y*gaussianPDFReal v 1 y+
      density ρ y*(g (y-v)*gaussianPDFReal v 1 y))/p) ξ :=
    (((section_int ξ y).const_mul _).add (hj.const_mul _)).div_const _
  unfold Adjacent.charge
  refine le_trans (b:=∫ v, (gauged ρ f y*gaussianPDFReal v 1 y+
      density ρ y*(g (y-v)*gaussianPDFReal v 1 y))/p ∂ξ) ?_ ?_
  · apply integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg (fun _ => le_max_right _ _)) hc
    filter_upwards [h] with v hv
    let b := gaussianPDFReal v 1 y
    let k := g (y-v)*b
    have hd : Integrable (fun u => (f (y-u)*gaussianPDFReal u 1 y*b+
      gaussianPDFReal u 1 y*k)/p) ρ :=
      ((hi.mul_const _).add ((section_int ρ y).mul_const _)).div_const _
    refine (integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _) hd ?_).trans_eq ?_
    · filter_upwards [hv] with u hu
      have hz : 0 ≤ b := gaussianPDFReal_nonneg ..
      have hm := gaussianPDFReal_nonneg u 1 y
      change max (-(gaussianPDFReal u 1 y*b/p*Adjacent.poly (y-u) (v-y))) 0 ≤ _
      have hg' := hg (y-v)
      have hf' := hf (y-u)
      unfold k
      apply max_le _ (by positivity)
      rw [← mul_neg,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hp.le
      linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hm hz)]
    rw [integral_div,integral_add (hi.mul_const _) ((section_int ρ y).mul_const _),
      integral_mul_const,integral_mul_const]
    rfl
  rw [integral_div,integral_add ((section_int ξ y).const_mul _) (hj.const_mul _),
    integral_const_mul,integral_const_mul]
  rfl

theorem weighted_union (τ : Measure ℝ) [IsFiniteMeasure τ]
    (hl : ρ+α ≤ τ) (hr : ξ ≤ τ) (hb : β ≤ ξ)
    (ho : 0 < density τ y)
    (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t)
    (hi : Integrable (fun u => f (y-u)*gaussianPDFReal u 1 y) (ρ+α))
    (hj : Integrable (fun v => g (y-v)*gaussianPDFReal v 1 y) ξ)
    (h₁ : ∀ᵐ v ∂ξ, ∀ᵐ u ∂ρ, -Adjacent.poly (y-u) (v-y) ≤ f (y-u)+g (y-v))
    (h₂ : ∀ᵐ v ∂β, ∀ᵐ u ∂α, -Adjacent.poly (y-u) (v-y) ≤ f (y-u)+g (y-v)) :
    max (-pairSum τ ρ ξ y) 0 + max (-pairSum τ α β y) 0 ≤ gauged (ρ+α) f y+gauged ξ g y := by
  have hi₁ := hi.mono_measure (show ρ ≤ ρ+α from le_add_of_nonneg_right bot_le)
  have hi₂ := hi.mono_measure (show α ≤ ρ+α from le_add_of_nonneg_left bot_le)
  have hu := (neg_le_charge τ ρ ξ y).trans (weighted_pair τ ho hf hg hi₁ hj h₁)
  have hv := (neg_le_charge τ α β y).trans (weighted_pair τ ho hf hg hi₂ (hj.mono_measure hb) h₂)
  have hp : 0 ≤ gauged ρ f y := integral_nonneg (fun _ => mul_nonneg (hf _) (gaussianPDFReal_nonneg ..))
  have hq : 0 ≤ gauged α f y := integral_nonneg (fun _ => mul_nonneg (hf _) (gaussianPDFReal_nonneg ..))
  have hs : 0 ≤ gauged ξ g y := integral_nonneg (fun _ => mul_nonneg (hg _) (gaussianPDFReal_nonneg ..))
  have ht : 0 ≤ density α y := integral_nonneg fun _ => gaussianPDFReal_nonneg ..
  have hc : gauged β g y ≤ gauged ξ g y := integral_mono_measure hb
    (.of_forall fun _ => mul_nonneg (hg _) (gaussianPDFReal_nonneg ..)) hj
  have hk : density ρ y + density α y ≤ density τ y := by
    have he := density_increasing hl y
    unfold density at *
    rwa [integral_add_measure (section_int ρ y) (section_int α y)] at he
  have hm : gauged (ρ+α) f y = gauged ρ f y+gauged α f y := integral_add_measure hi₁ hi₂
  refine (add_le_add hu hv).trans ?_
  rw [←add_div,div_le_iff₀ ho,hm]
  linarith only [mul_le_mul_of_nonneg_left (density_increasing hr y) hp,
    mul_le_mul_of_nonneg_left (density_increasing (hb.trans hr) y) hq,
    mul_le_mul_of_nonneg_left hc ht,mul_le_mul_of_nonneg_right hk hs]

theorem remote_total (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (hs : τ = ρ+α+ξ) (hb : β ≤ ξ)
    (hf : ∀ t, 0 ≤ f t) (hm : Measurable f) (hi : Integrable f noise)
    (h₁ : ∀ y, ∀ᵐ v ∂ξ, ∀ᵐ u ∂ρ, -Adjacent.poly (y-u) (v-y) ≤ f (y-u)+f (v-y))
    (h₂ : ∀ y, ∀ᵐ v ∂β, ∀ᵐ u ∂α, -Adjacent.poly (y-u) (v-y) ≤ f (y-u)+f (v-y)) :
    (∫ y, max (-pairSum τ ρ ξ y) 0 + max (-pairSum τ α β y) 0) ≤ ∫ s, f s ∂noise := by
  have hl : ρ+α ≤ τ := (le_add_of_nonneg_right bot_le).trans_eq hs.symm
  have hr : ξ ≤ τ := (le_add_of_nonneg_left bot_le).trans_eq hs.symm
  have h₀ : (ρ+α).real univ+ξ.real univ = 1 := by
    have hx : τ.real univ = 1 := probReal_univ
    rwa [hs,Measure.real,Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hx
  obtain ⟨hj,he⟩ := V11.RMS.mirror hm hi
  obtain ⟨ha,hd,hc⟩ := gauge (ρ+α) hm hi
  obtain ⟨hh,hu,hv⟩ := gauge ξ (hm.comp measurable_neg) hj
  change (∫ y, gauged ξ (f ∘ Neg.neg) y) = ξ.real univ*(∫ z, f (-z) ∂noise) at hv
  rw [he] at hv
  rw [←one_mul (∫ s, f s ∂noise),←h₀,add_mul,←hc,←hv,←integral_add hd hu]
  apply integral_mono_of_nonneg (.of_forall fun _ => add_nonneg (le_max_right _ _) (le_max_right _ _)) (hd.add hu)
  filter_upwards [ha,hh] with y hy hy'
  exact weighted_union τ hl hr hb (density_pos τ y) hf (fun t => hf (-t)) hy hy'
    (by simpa only [Function.comp_apply,neg_sub] using h₁ y)
    (by simpa only [Function.comp_apply,neg_sub] using h₂ y)

theorem poles_total (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (hs : τ = ρ+α+ξ) (hb : β ≤ ξ)
    (hr0 : 0 ≤ r) (hr1 : 1 ≤ r*(D-r)) (hd : r ≤ D)
    (h₁ : ∀ᵐ v ∂ξ, ∀ᵐ u ∂ρ, D ≤ v-u)
    (h₂ : ∀ᵐ v ∂β, ∀ᵐ u ∂α, D ≤ v-u) :
    (∫ y, max (-pairSum τ ρ ξ y) 0 + max (-pairSum τ α β y) 0)/0.08 ≤
      25*((D-r)^2+3)*bell (D-r) := by
  let f := (Ici (D-r)).indicator (fun x => 2*x*(1+x^2))
  have hf : ∀ t, 0 ≤ f t := indicator_nonneg fun x hx => by
    have hx' : 0 ≤ x := (sub_nonneg.mpr hd).trans hx
    positivity
  have hm : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Ici
  have hi : Integrable f noise := by
    unfold f
    rw [show (fun x : ℝ => 2*x*(1+x^2))=(fun x => 2*(x+x^3)) by ext x;ring]
    exact ((Remote.centered_noise.1.add (noise_int 3)).const_mul _).indicator measurableSet_Ici
  have he {ρ ξ : Measure ℝ} (h : ∀ᵐ v ∂ξ, ∀ᵐ u ∂ρ, D ≤ v-u) (y : ℝ) : ∀ᵐ v ∂ξ, ∀ᵐ u ∂ρ, -Adjacent.poly (y-u) (v-y) ≤ f (y-u)+f (v-y) := by
    filter_upwards [h] with v hv
    filter_upwards [hv] with u hu
    apply price_max hf
    have hx : D ≤ y-u+(v-y) := by linarith only [hu]
    have hz := hr0.trans (hd.trans hx)
    rcases lt_or_ge ((y-u)*(v-y)) 1 with hj|hj
    · have hh := bottleneck hr0 hx hr1 hj
      have hp : D-r ≤ max (y-u) (v-y) := by linarith only [hh,hx,min_add_max (y-u) (v-y)]
      unfold f
      rw [indicator_of_mem (mem_Ici.mpr hp)]
      exact (neg_le_abs _).trans ((negative_poly hz hj.le).trans (mul_le_mul_of_nonneg_right
        (by linarith only [le_max_left (y-u) (v-y),le_max_right (y-u) (v-y)]) (by positivity)))
    have hs : 0 ≤ Adjacent.poly (y-u) (v-y) := mul_nonneg hz (sub_nonneg.mpr hj)
    exact (neg_nonpos.mpr hs).trans (hf _)
  have hh := remote_total τ hs hb hf hm hi (he h₁) (he h₂)
  unfold f at hh
  rw [integral_indicator measurableSet_Ici] at hh
  exact (div_le_div_of_nonneg_right hh (by norm_num : 0 ≤ (0.08:ℝ))).trans_eq
    (negative_remote_tail _)

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankExternal.lean
section
/-! The remote negative allowance uses exactly the mass of the original
law. The two nonincident families are estimated together before integrating. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 50000
set_option maxHeartbeats 11200000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q r u v m y g D x z ℓ d : ℝ}

def exteriorLoss (p D : ℝ) := 25*((D-0.131)^2+3)*bell (D-0.131)/Q₀ p
def contactLoss (g b j d : ℝ) :=
  (g+1)*(b+j)/0.08*((d-0.26)+2/(d-0.26))*bell (d-0.26)
def exteriorNeg (T : ℝ → ℝ) (a p q y : ℝ) :=
  max (-pairSum (law T) (west T a) (east T p) y) 0 +
  max (-pairSum (law T) (cell T a p) (east T q) y) 0
def contactNeg (T : ℝ → ℝ) (a p q y : ℝ) :=
  max (-pairSum (law T) (cell T a p) (cell T p q) y) 0

theorem exterior_total (ht : T ∈ classical.canonical)
    (w : Window T a p) (v : Window T p q)
    (hd : 8.4 ≤ D) (hl : D ≤ T p-leftSignal T a) (hr : D ≤ T q-leftSignal T p) :
    Integrable (exteriorNeg T a p q) ∧
    (∫ y, exteriorNeg T a p q y)/0.08/Q₀ p ≤ exteriorLoss p D := by
  letI : IsProbabilityMeasure (law T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have h₁ : law T = west T a + cell T a p + east T p := by
    rw [←west_split ht w.order]
    exact split_signals (canonical_policy ht) p
  have h₂ : ∀ᵐ y ∂east T p, ∀ᵐ x ∂west T a, D ≤ y-x := by
    filter_upwards [east_limit ht p] with y hy
    filter_upwards [west_limit ht a] with x hx
    linarith only [hl,hy,hx]
  have h₃ : ∀ᵐ y ∂east T q, ∀ᵐ x ∂cell T a p, D ≤ y-x := by
    filter_upwards [east_limit ht q] with y hy
    filter_upwards [ae_mono (cell_upper ht w.order) (west_limit ht p)] with x hx
    linarith only [hr,hy,hx]
  have h₄ := poles_total (law T) h₁ (above_right ht v.order)
    (r:=0.131) (by norm_num) (by linarith only [hd]) (by linarith only [hd]) h₂ h₃
  have hi := (energy_pair (controlled ht a).1 (controlled ht p).2).1
  have hj := (energy_pair ((cell_upper ht w.order).trans (controlled ht p).1)
    (controlled ht q).2).1
  exact ⟨(hi.neg.sup (integrable_zero ..)).add (hj.neg.sup (integrable_zero ..)),
    div_le_div_of_nonneg_right h₄ (Geo.tpos classical p).le⟩

theorem contact_total (ht : T ∈ classical.canonical)
    (w : Window T a p) (v : Window T p q) (hd : 4.2 ≤ d) (hd' : d ≤ T p-leftSignal T p) :
    Integrable (contactNeg T a p q) ∧
    (∫ y, contactNeg T a p q y)/0.08/Q₀ p ≤
      contactLoss (μ T p q-μ T a p) (priorRatio a p) (1-ratioQ p q) d := by
  letI : IsProbabilityMeasure (law T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  let g := μ T p q-μ T a p
  let ρ := cell T a p
  let ξ := cell T p q
  have hl : ρ ≤ law T := (cell_upper ht w.order).trans (controlled ht p).1
  have hr : ξ ≤ law T := (cell_lower ht v.order).trans (controlled ht p).2
  have h₂ : ∀ᵐ y ∂ξ, ∀ᵐ x ∂ρ, d ≤ y-x ∧ y-x ∈ Icc (g-1) (g+1) := by
    filter_upwards [ae_mono (cell_lower ht v.order) (east_limit ht p),
      ae_mono (cell_upper ht v.order) (west_limit ht q)] with y hy hy'
    filter_upwards [ae_mono (cell_lower ht w.order) (east_limit ht a),
      ae_mono (cell_upper ht w.order) (west_limit ht p)] with x hx hx'
    unfold g
    exact ⟨by linarith only [hy,hx',hd'],
      by linarith only [hy,hx',v.deviation.1,w.deviation.2],
      by linarith only [hy',hx,v.deviation.2,w.deviation.1]⟩
  have hp : 0 < Q₀ p := Geo.tpos _ _
  have h₃ : 4.2 ≤ g := (jump_gap w v).le
  have h₄ := debit_incident (law T) (density_increasing hl) (density_increasing hr)
    (density_pos (law T)) h₃ hd h₂
  refine ⟨(energy_pair hl hr).1.neg.sup (integrable_zero ..),
    (div_le_div_of_nonneg_right h₄ hp.le).trans (le_of_eq ?_)⟩
  have h₅ : ρ.real univ+ξ.real univ = Q₀ p*(priorRatio a p+(1-ratioQ p q)) := by
    rw [mass_diff ht w.order,mass_diff ht v.order]
    change Q₀ a-Q₀ p+(Q₀ p-Q₀ q) = Q₀ p*((Q₀ a-Q₀ p)/Q₀ p+(1-Q₀ q/Q₀ p))
    field_simp
  rw [h₅,contactLoss]
  unfold g
  field_simp

theorem signed_negative_total (ht : T ∈ classical.canonical)
    (w : Window T a p) (v : Window T p q) (hd : 4.2 ≤ d) (hd' : d ≤ T p-leftSignal T p)
    (hD : 8.4 ≤ D) (hl : D ≤ T p-leftSignal T a) (hr : D ≤ T q-leftSignal T p) :
    (∫ y, max (-signed T p (μ T a p) y) 0) ≤
      contactLoss (μ T p q-μ T a p) (priorRatio a p) (1-ratioQ p q) d + exteriorLoss p D := by
  obtain ⟨hi,he⟩ := contact_total ht w v hd hd'
  obtain ⟨hj,hf⟩ := exterior_total ht w v hD hl hr
  have hp : 0 < 0.08*Q₀ p := mul_pos (by norm_num) (Geo.tpos classical p)
  have hh (y : ℝ) : max (-pairSum (law T) (west T p) (east T p) y) 0 ≤
      contactNeg T a p q y+exteriorNeg T a p q y := by
    have hu : pairSum (law T) (west T p) (east T p) y =
        pairSum (law T) (west T a) (east T p) y +
        (pairSum (law T) (cell T a p) (cell T p q) y +
        pairSum (law T) (cell T a p) (east T q) y) := by
      rw [west_split ht w.order,sum_left]
      congr 1
      rw [east_split ht v.order,sum_right]
    rw [hu,contactNeg,exteriorNeg]
    refine max_le ?_ (add_nonneg (le_max_right ..) (add_nonneg (le_max_right ..) (le_max_right ..)))
    linarith only [le_max_left (-pairSum (law T) (west T a) (east T p) y) 0,
      le_max_left (-pairSum (law T) (cell T a p) (cell T p q) y) 0,
      le_max_left (-pairSum (law T) (cell T a p) (east T q) y) 0]
  unfold signed
  simp_rw [scaled_negative _ hp]
  rw [integral_div,integral_add_right_eq_self
    (fun x => max (-pairSum (law T) (west T p) (east T p) x) 0) (μ T a p)]
  have hw := integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _) (hi.add hj)
    (.of_forall hh)
  refine (div_le_div_of_nonneg_right hw hp.le).trans ?_
  rw [integral_add' hi hj,←div_div,add_div,add_div]
  exact add_le_add he hf

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankScreens.lean
section
/-! Consequences of the analytic screens at an actual cut. The lower
estimate needs neither the sign of the remote pressure nor a trapezoid
estimate. The upper estimate has a free split point t. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
set_option maxRecDepth 50000
set_option maxHeartbeats 11200000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q r u v m y g D x z ℓ d k t : ℝ}

theorem screened_lower (ht : T ∈ classical.canonical)
    (w : Window T a p) (v : Window T p q) (hd : 4.2 ≤ d) (hd' : d ≤ T p-leftSignal T p)
    (hD : 8.4 ≤ D) (hl : D ≤ T p-leftSignal T a) (hr : D ≤ T q-leftSignal T p)
    (hk : Panels (F₀ T a p q) x z k)
    (hx : Adjacent.margin (μ T p q-μ T a p) ≤ x)
    (hz : z ≤ μ T p q-μ T a p-Adjacent.margin (μ T p q-μ T a p)) :
    k-contactLoss (μ T p q-μ T a p) (priorRatio a p) (1-ratioQ p q) d - exteriorLoss p D ≤
      averageForce classical T p := by
  have hn := signed_negative_total ht w v hd hd' hD hl hr
  obtain ⟨hi,he⟩ := signed_int ht p (μ T a p)
  have hu := hk.payment hi (fun y hy => signed_middle ht w v y
    ⟨hx.trans hy.1,hy.2.trans hz⟩)
  rw [he] at hu
  linarith only [hu,hn]

theorem screened_upper (ht : T ∈ classical.canonical)
    (w : Window T a p) (v : Window T p q)
    (hg : μ T p q-μ T a p ∈ Icc (4.2:ℝ) 12.1) (hp : p ≤ 34.5)
    (hx : t ∈ Icc 0.5 (μ T p q-μ T a p-0.5))
    (hba : b < a) (hb : 4.2 ≤ T b-leftSignal T b) (hₐ : 4.2 ≤ T a-leftSignal T a)
    (hl : ℓ-0.5 ≤ μ T a p-leftSignal T a) (hr : r-0.5 ≤ T q-μ T p q) :
    let g := μ T p q-μ T a p
    averageForce classical T p ≤
      Screened.price (1-ratioQ p q) g t + Screened.price (priorRatio a p) g (g-t) +
      remotePrice T b a p q ℓ r := by
  let g := μ T p q-μ T a p
  letI := w.probability ht
  letI := v.probability ht
  obtain ⟨hv,hv'⟩ := external_int ht w v hba hb hₐ hl hr
  obtain ⟨hi,he⟩ := signed_int ht p (μ T a p)
  have hf := restricted_int ht w v hg hp
  have hn : Integrable (fun y => max (F₀ T a p q y) 0) :=
    hf.sup (integrable_zero ..)
  have hy (y : ℝ) : signed T p (μ T a p) y ≤ max (F₀ T a p q y) 0 +
      external T b a p q (y+μ T a p) := by
    refine (point_contrast ht hba w v y).2.trans (add_le_add ?_ le_rfl)
    rcases le_total 0 (F₀ T a p q y) with h|h
    · rw [max_eq_right (neg_nonpos.mpr h),max_eq_left h,add_zero]
    rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h,add_neg_cancel]
  have hu := integral_mono hi (hn.add (hv.comp_add_right (μ T a p))) hy
  rw [he,integral_add' hn (hv.comp_add_right (μ T a p)),
    integral_add_right_eq_self (external T b a p q) (μ T a p)] at hu
  refine hu.trans (add_le_add ?_ hv')
  rw [force_model ht w v hg hp] at hf ⊢
  have h := w.narrow ht
  have h' : Narrow (centered T a p) 0.011 :=
    ⟨h.strip,h.zero,h.variance.trans (by norm_num)⟩
  exact Screened.whole h' (narrow_turn (v.narrow ht)) (coefficient_range w hp).1
    (posterior_range v).1 hg hx hf

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankCorners.lean
section
/-! A positive lower panel sum can be combined with an affine loss at
each of the two prior mass corners. The tangent estimate is used at the
actual mass, so the two endpoint witnesses may use different grids. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Adjacent.Screened
open Parameters Transfer Central Local TableBound V13.Discrete
set_option maxHeartbeats 8000000
set_option maxRecDepth 36000
set_option Elab.async false
set_option autoImplicit false
variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {l r u v z t a b c g G H A B C D k M j J L R : ℝ} {F f : ℝ → ℝ}

theorem corners_exist (h : b ∈ Icc a c) :
    ∃ t ∈ Icc (0:ℝ) 1, b = t*a+(1-t)*c := by
  rcases (h.1.trans h.2).eq_or_lt with h'|h'
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith only [h.1,h.2,h']⟩
  have hp := sub_pos.mpr h'
  refine ⟨(c-b)/(c-a),⟨div_nonneg (sub_nonneg.mpr h.2) hp.le,?_⟩,?_⟩
  · rw [div_le_iff₀ hp]
    linarith only [h.1]
  field_simp
  ring

def ratioMass (A B j a : ℝ) := a*j/(a*A+j*B)

theorem ratio_tangent (ha : 0 < a) (hb : 0 < b) (hj : 0 < j) (hA : 0 < A) (hB : 0 < B) :
    ratioMass A B j a ≤ ratioMass A B j b + (a-b)*(j^2*B/(b*A+j*B)^2) := by
  have he : ratioMass A B j b + (a-b)*(j^2*B/(b*A+j*B)^2) - ratioMass A B j a =
      (a-b)^2*j^2*A*B/((a*A+j*B)*(b*A+j*B)^2) := by
    unfold ratioMass
    field_simp
    ring
  rw [←sub_nonneg,he]
  positivity

theorem ratio_corners (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hj : 0 < j) (hJ : j ≤ J) (hA : 0 < A) (hB : 0 < B)
    (ht : t ∈ Icc (0:ℝ) 1) (he : b = t*a+(1-t)*c) :
    t*ratioMass A B j a+(1-t)*ratioMass A B j c ≤ ratioMass A B J b := by
  have h₁ := mul_le_mul_of_nonneg_left (ratio_tangent ha hb hj hA hB) ht.1
  have h₂ := mul_le_mul_of_nonneg_left (ratio_tangent hc hb hj hA hB) (sub_nonneg.mpr ht.2)
  have h₃ := congrArg (fun z => z*(j^2*B/(b*A+j*B)^2)) he
  have h₄ : ratioMass A B j b ≤ ratioMass A B J b := masses_mono hb hj hA hB le_rfl hJ
  linarith only [h₁,h₂,h₃,h₄]

def positive (μ ν : Measure ℝ) (b j y : ℝ) := max (realForce μ ν b j y) 0

theorem positive_ratio (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hb : 0 < b) (hj : 0 < j) (y : ℝ) :
    positive μ ν b j y = ratioMass (Z μ y) (Z ν y) j b *
      max (unitFactor/0.08*numerator μ ν y) 0 := by
  have h₁ := Zpos μ y
  have h₂ := Zpos ν y
  have hm : 0 ≤ ratioMass (Z μ y) (Z ν y) j b := by unfold ratioMass;positivity
  rw [positive,mul_max_of_nonneg _ _ hm,mul_zero,realForce,ratioMass]
  congr 1
  ring

theorem positive_corners (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hj : 0 < j) (hJ : j ≤ J)
    (ht : t ∈ Icc (0:ℝ) 1) (he : b = t*a+(1-t)*c) (y : ℝ) :
    t*positive μ ν a j y+(1-t)*positive μ ν c j y ≤ positive μ ν b J y := by
  rw [positive_ratio μ ν ha hj,positive_ratio μ ν hc hj,positive_ratio μ ν hb (hj.trans_le hJ),
    ←mul_assoc,←mul_assoc,←add_mul]
  exact mul_le_mul_of_nonneg_right
    (ratio_corners ha hb hc hj hJ (Zpos μ y) (Zpos ν y) ht he) (le_max_right ..)

theorem positive_int (h : enclosed μ G) (k : enclosed ν G)
    (hb : 0 < b) (hj : 0 < j) (hj' : j ≤ 1) :
    Integrable (positive μ ν b j) := by
  have hB := force_band h k hb hj hj'
  have hi := (hB.bound 0 (base_line hB)).1
  simp only [Complex.ofReal_zero,zero_mul,add_zero,force_real h k] at hi
  have hu : Integrable (realForce μ ν b j) := by
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
      Complex.reCLM.integrable_comp hi
  exact hu.sup (integrable_zero ..)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Panels.middle (h : Panels (realForce μ ν b j) l r k)
    (hi : Integrable (positive μ ν b j)) (hl : L ≤ l) (hr : r ≤ R) :
    k ≤ ∫ y in Icc L R, positive μ ν b j y := by
  have he := h.apply hi (fun _ _ => le_max_left ..)
  rw [intervalIntegral.integral_of_le h.ordered] at he
  exact he.trans (setIntegral_mono_set hi.integrableOn (.of_forall fun _ => le_max_right ..)
    (.of_forall fun _ hy => ⟨hl.trans hy.1.le,hy.2.trans hr⟩))

theorem combined_price (h : enclosed μ G) (k : enclosed ν G)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hj : 0 < j) (hJ : j ≤ J) (hj' : J ≤ 1)
    (ht : t ∈ Icc (0:ℝ) 1) (he : b = t*a+(1-t)*c)
    (h₁ : Panels (realForce μ ν a j) l r A) (h₂ : Panels (realForce μ ν c j) u v B)
    (hl : L ≤ l) (hr : r ≤ R) (hu : L ≤ u) (hv : v ≤ R)
    (hi : Integrable f) (hf : ∀ y ∈ Icc L R, realForce μ ν b J y ≤ f y) :
    t*A+(1-t)*B-(∫ y, max (-f y) 0) ≤ ∫ y, f y := by
  have hi₁ := positive_int h k ha hj (hJ.trans hj')
  have hi₂ := positive_int h k hc hj (hJ.trans hj')
  have hA := h₁.middle hi₁ hl hr
  have hB := h₂.middle hi₂ hu hv
  have hf' : Integrable (fun y => max (f y) 0) := hi.sup (integrable_zero ..)
  have hi₃ := (hi₁.const_mul t).add (hi₂.const_mul (1-t))
  have hh : (∫ y in Icc L R, t*positive μ ν a j y+(1-t)*positive μ ν c j y) ≤
      ∫ y in Icc L R, max (f y) 0 := by
    apply integral_mono_ae hi₃.integrableOn hf'.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact (positive_corners μ ν ha hb hc hj hJ ht he y).trans (max_le_max (hf y hy) le_rfl)
  rw [integral_add (hi₁.const_mul t).integrableOn (hi₂.const_mul (1-t)).integrableOn,
    integral_const_mul,integral_const_mul] at hh
  have h₃ := (add_le_add (mul_le_mul_of_nonneg_left hA ht.1)
    (mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ht.2))).trans
    (hh.trans (setIntegral_le_integral hf' (.of_forall fun _ => le_max_right ..)))
  refine (sub_le_sub h₃ le_rfl).trans_eq ?_
  rw [←integral_sub hf' (show Integrable (fun y => max (-f y) 0) from hi.neg.sup (integrable_zero ..))]
  apply integral_congr_ae
  filter_upwards with y
  rcases le_total 0 (f y) with hy|hy
  · rw [max_eq_left hy,max_eq_right (neg_nonpos.mpr hy),sub_zero]
  rw [max_eq_right hy,max_eq_left (neg_nonneg.mpr hy),zero_sub,neg_neg]

end Wits.Gaussian.V14.Adjacent.Screened

end
end
-- V14RankEndpoints.lean
section
/-! Positive panel sums at the two mass corners give one lower pressure
test for the complete prior box. The incident charge is affine in each
mass, including at the actual (unrounded) mass. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
set_option maxRecDepth 50000
set_option maxHeartbeats 9100000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c p q r l u v m y g D x z ℓ d k t j J A B : ℝ}

theorem contact_mixed (hg : 4.2 ≤ g) (hd : 4.2 ≤ d) (hj : J ≤ 1)
    (he : x = t*b+(1-t)*c) :
    contactLoss g x J d ≤ t*contactLoss g b 1 d+(1-t)*contactLoss g c 1 d := by
  have hg' : 0 < g := by linarith only [hg]
  have hd' : 0 < d-0.26 := by linarith only [hd]
  have h₀ : 0 ≤ bell (d-0.26) := by
    simpa only [translated_bell,sub_zero] using gaussianPDFReal_nonneg 0 1 (d-0.26)
  have hk : 0 ≤ (g+1)/0.08*((d-0.26)+2/(d-0.26))*bell (d-0.26) := by positivity
  let K := (g+1)/0.08*((d-0.26)+2/(d-0.26))*bell (d-0.26)
  have ha (B E : ℝ) : contactLoss g B E d = (B+E)*K := by
    unfold K contactLoss
    ring
  rw [ha,ha,ha,he]
  exact (mul_le_mul_of_nonneg_right (add_le_add (le_refl (t*b+(1-t)*c)) hj) (show 0 ≤ K from hk)).trans_eq (by ring)

theorem checked_corners (ht : T ∈ classical.canonical)
    (w : Window T a p) (v' : Window T p q)
    (hg : μ T p q-μ T a p ∈ Icc (4.2:ℝ) 12.1) (hp : p ≤ 34.5)
    (hd : 4.2 ≤ d) (hd' : d ≤ T p-leftSignal T p)
    (hD : 8.4 ≤ D) (hl : D ≤ T p-leftSignal T a) (hr : D ≤ T q-leftSignal T p)
    (hb : 0 < b) (hc : priorRatio a p ∈ Icc b c)
    (hj : 0 < j) (hJ : j ≤ 1-ratioQ p q)
    (h₁ : Panels (realForce (centered T a p)
      (Adjacent.turn (Adjacent.turn (centered T p q) 0) (μ T p q-μ T a p)) b j) l r A)
    (h₂ : Panels (realForce (centered T a p)
      (Adjacent.turn (Adjacent.turn (centered T p q) 0) (μ T p q-μ T a p)) c j) u v B)
    (hx : Adjacent.margin (μ T p q-μ T a p) ≤ l)
    (hz : r ≤ μ T p q-μ T a p-Adjacent.margin (μ T p q-μ T a p))
    (hu : Adjacent.margin (μ T p q-μ T a p) ≤ u)
    (hv : v ≤ μ T p q-μ T a p-Adjacent.margin (μ T p q-μ T a p))
    (hA : k ≤ A-contactLoss (μ T p q-μ T a p) b 1 d)
    (hB : k ≤ B-contactLoss (μ T p q-μ T a p) c 1 d) :
    k - exteriorLoss p D ≤ averageForce classical T p := by
  letI := w.probability ht
  letI := v'.probability ht
  obtain ⟨ha,hb'⟩ := signals_span
    (show μ T p q-μ T a p ∈ Icc (0:ℝ) 12.1 from ⟨by linarith only [hg.1],hg.2⟩)
    (w.narrow ht).limit (turn_limit (narrow_turn (v'.narrow ht)) _)
  have hs := signed_middle ht w v'
  dsimp only at hs
  rw [force_model ht w v' hg hp] at hs
  obtain ⟨t,ht',he⟩ := corners_exist hc
  have hq := (posterior_range v').2
  obtain ⟨hi,hf⟩ := signed_int ht p (μ T a p)
  have hm := combined_price ha hb' hb (hb.trans_le hc.1) ((hb.trans_le hc.1).trans_le hc.2)
    hj hJ hq ht' he h₁ h₂ hx hz hu hv hi hs
  rw [hf] at hm
  have hn := signed_negative_total ht w v' hd hd' hD hl hr
  have hk := contact_mixed hg.1 hd hq he
  linarith only [hm,hn,hk,mul_le_mul_of_nonneg_left hA ht'.1,
    mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ht'.2)]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankHigh.lean
section
/-! A first pressure test from two end observations and three a priori
mass ratios. The previous and next gaps can be omitted at this stage. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
set_option maxRecDepth 50000
set_option maxHeartbeats 9700000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b p q r u v m y g D x z ℓ d k t : ℝ}

def omittedMass (r D : ℝ) :=
  8.84*Real.sqrt r*Real.exp (-D^2/8)*farPolynomial (D+1)

theorem omitted_compare {ρ ξ : Measure ℝ} (hd : 8.4 ≤ D)
    (h : ρ.real univ*ξ.real univ/(Q₀ p)^2 ≤ r) :
    omitted ρ ξ p D ≤ omittedMass r D := by
  have hp : 0 < Q₀ p := Geo.tpos _ _
  have ht := Real.sqrt_le_sqrt h
  rw [Real.sqrt_div (mul_nonneg measureReal_nonneg measureReal_nonneg),Real.sqrt_sq hp.le] at ht
  have hu : 0 < D := by linarith only [hd]
  rw [omitted,omittedMass,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) (Real.exp_pos _).le)
    (by unfold farPolynomial;positivity)

def baseDistance (g : ℝ) := max 8.4 (g+3.7)

theorem base_zero (g : ℝ) : separation g 0 = baseDistance g := by
  unfold separation baseDistance
  rw [max_eq_left (show (0:ℝ)-0.5 ≤ 4.2 by norm_num)]
  congr 1
  ring

theorem base_costs (ht : T ∈ classical.canonical)
    (w : Window T a p) (ha : b < a) :
    let D := baseDistance (μ T p q-μ T a p)
    remotePrice T b a p q 0 0 ≤ omittedMass (Q₀ b/Q₀ p) D +
      omittedMass (1/Q₀ p) (D+4.2) + omittedMass (priorRatio a p*ratioQ p q) D := by
  obtain ⟨h₁,h₂,h₃⟩ := mass_products (q:=q) ht ha w.order
  have hp : 0 < Q₀ p := Geo.tpos _ _
  have ha' : 0 < Q₀ a := Geo.tpos _ _
  have h₄ : priorRatio b a*(1+priorRatio a p) ≤ Q₀ b/Q₀ p := by
    unfold priorRatio
    rw [show (Q₀ b-Q₀ a)/Q₀ a*(1+(Q₀ a-Q₀ p)/Q₀ p) = (Q₀ b-Q₀ a)/Q₀ p by field_simp; ring]
    exact div_le_div_of_nonneg_right (sub_le_self _ ha'.le) hp.le
  have hd : 8.4 ≤ baseDistance (μ T p q-μ T a p) := le_max_left ..
  dsimp only [remotePrice]
  rw [base_zero]
  exact add_le_add (add_le_add (omitted_compare hd (h₁.le.trans h₄))
    (omitted_compare (by linarith only [hd]) h₂)) (omitted_compare hd h₃.le)

theorem base_high (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hx : t ∈ Icc 0.5 (μ T p q-μ T a p-0.5)) :
    let g := μ T p q-μ T a p
    let D := baseDistance g
    let b := leftN ht a
    let B := priorRatio a p
    let q' := ratioQ p q
    μ T p q-p-τ p+q'*3.95 ≤
      Screened.price (1-q') g t+Screened.price B g (g-t)+
        (omittedMass (Q₀ b/Q₀ p) D+omittedMass (1/Q₀ p) (D+4.2)+omittedMass (B*q') D) := by
  obtain ⟨w,z⟩ := pair ht (ho T ht).1 (hc T ht) (he T ht) hw ha hp hq hn hm
  obtain ⟨hb,hba⟩ := leftN_spec ht a
  obtain ⟨hr,hr'⟩ := rightN_spec ht q
  have hu := hn.1.le.trans hw.2
  have hv : -a ≤ 34.5 := by linarith only [hw.1,w.width]
  have hb' := ray_jump ht ho hc he (hba.1.le.trans hu) hv hb ha hba
  have ha' := ray_jump ht ho hc he hu (by linarith only [hw.1]) ha hp hn
  have hl : T a ≤ μ T a p := w.mean_limits.1
  have hj : μ T p q ≤ leftSignal T q := z.mean_limits.2.1
  have hg := (base_box ht (ho _ ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm).2.2.2
  have h₁ := (source_box ht (ho _ ht).1 (hc _ ht) (he _ ht) hw hp hq hr hm hr').1
  have h₂ := screened_upper ht w z hg hw.2 hx hba.1 hb'.le ha'.le (ℓ:=0) (r:=0)
    (by linarith only [ha',hl]) (by linarith only [z.jump,hj])
  exact h₁.trans (h₂.trans (add_le_add le_rfl (base_costs (q:=q) ht w hba.1)))

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankLow.lean
section
/-! First pressure exclusion at the lower edge of the gap table.
Each corner can use a different collection of observation subintervals. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
set_option maxRecDepth 50000
set_option maxHeartbeats 9700000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a b c p q r l u v m y g D x z ℓ d k t j J A B : ℝ}

def baseJump (p g : ℝ) := max (if 15.5 ≤ p then 4.6 else 4.2) (g - if 6.45 ≤ p then 0.61 else 1)

theorem margin_one (hg : 4.2 ≤ g) : Adjacent.margin g ≤ 1.1 := by
  have hd : 0 < g-1.4 := by linarith only [hg]
  rw [Adjacent.margin,←le_sub_iff_add_le',div_le_iff₀ hd]
  linarith only [hg]

theorem base_low (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hd : d ≤ baseJump p (μ T p q-μ T a p)) (hd' : 4.2 ≤ d)
    (hD : D ≤ baseDistance (μ T p q-μ T a p)) (hD' : 8.4 ≤ D)
    (hb : 0 < b) (hB : priorRatio a p ∈ Icc b c)
    (hj : 0 < j) (hJ : j ≤ 1-ratioQ p q)
    (h₁ : Panels (realForce (centered T a p)
      (Adjacent.turn (Adjacent.turn (centered T p q) 0) (μ T p q-μ T a p)) b j) l r A)
    (h₂ : Panels (realForce (centered T a p)
      (Adjacent.turn (Adjacent.turn (centered T p q) 0) (μ T p q-μ T a p)) c j) u v B)
    (hx : 1.1 ≤ l) (hz : 1.1 ≤ μ T p q-μ T a p-r)
    (hu : 1.1 ≤ u) (hv : 1.1 ≤ μ T p q-μ T a p-v)
    (hL : k ≤ A-contactLoss (μ T p q-μ T a p) b 1 d)
    (hR : k ≤ B-contactLoss (μ T p q-μ T a p) c 1 d) :
    k-exteriorLoss p D ≤ μ T p q-p-τ p+ratioQ p q*sourceMax p q (rightN ht q) := by
  obtain ⟨w,z⟩ := pair ht (ho T ht).1 (hc T ht) (he T ht) hw ha hp hq hn hm
  obtain ⟨hr,hr'⟩ := rightN_spec ht q
  have ha' := ray_jump ht ho hc he (hn.1.le.trans hw.2)
    (by linarith only [hw.1]) ha hp hn
  have hl : T a ≤ μ T a p := w.mean_limits.1
  have hi : μ T p q ≤ leftSignal T q := z.mean_limits.2.1
  have hg := (base_box ht (ho _ ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm).2.2.2
  have h₃ := hd.trans (jump_box ht (ho _ ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm)
  rw [←base_zero] at hD
  have h₄ := hD.trans (west_distance w z ha'.le (by linarith only [ha',hl]))
  have h₅ := hD.trans (east_distance w z (by linarith only [z.jump,hi]))
  have h₆ := margin_one hg.1
  have h₇ := (source_box ht (ho _ ht).1 (hc _ ht) (he _ ht) hw hp hq hr hm hr').2
  exact (checked_corners ht w z hg hw.2 hd' h₃ hD' h₄ h₅ hb hB hj hJ h₁ h₂
    (h₆.trans hx) (by linarith only [hz,h₆]) (h₆.trans hu) (by linarith only [hv,h₆]) hL hR).trans h₇

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankReweight.lean
section
/-! Only the masses of the two incident signal laws are changed.
Their conditional supports, including the jump at the common cut, stay
fixed. This permits evaluating the positive pressure at a mass corner
and charging the signed negative part at that same corner. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
set_option Elab.async false
set_option autoImplicit false
variable {ρ ξ : Measure ℝ} {b j B J g l r y : ℝ}
variable {T : ℝ → ℝ} {a p q : ℝ}

theorem scaled_ae {P : ℝ → Prop} (hb : 0 < b) :
    (∀ᵐ y ∂Adjacent.rescaled ρ b 1, P y) ↔ (∀ᵐ y ∂ρ, P y) := by
  rw [ae_iff,ae_iff,Adjacent.rescaled,Measure.smul_apply,smul_eq_mul,mul_one,mul_eq_zero,
    or_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hb)]

theorem weight_total (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hb : 0 < b) :
    (Adjacent.rescaled ρ b 1).real univ=b := by
  rw [Measure.real,Adjacent.rescaled,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,mul_one,
    ENNReal.toReal_ofReal hb.le]

theorem weight_finite (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (b : ℝ) :
    IsFiniteMeasure (Adjacent.rescaled ρ b 1) := by
  constructor
  rw [Adjacent.rescaled,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  exact ENNReal.ofReal_lt_top

theorem incident_support (ht : T ∈ classical.canonical) (w : Window T a p) (v : Window T p q) :
    let g := μ T p q-μ T a p
    let ρ := centered T a p
    let ξ := Adjacent.turn (Adjacent.turn (centered T p q) 0) g
    ∀ᵐ y ∂ξ, ∀ᵐ x ∂ρ, 4.2 ≤ y-x ∧ y-x ∈ Icc (g-1) (g+1) := by
  let l := μ T a p
  have hs {A C : ℝ} (h : A < C) {P : ℝ → Prop} (hu : ∀ᵐ x ∂translate l (cell T A C), P x) :
      ∀ᵐ x ∂Adjacent.OneSided.LaterVerified.Restored.part classical T l (Ioc A C), P x := by
    let b := Outer.Debit.Source.mass classical A C / Q₀ p
    have hp : 0 < Q₀ p := Geo.tpos _ _
    have hb : 0 < b := div_pos (Outer.Debit.Source.pos _ h) hp
    have he := scaled_incident (q:=p) ht h l (show b*Q₀ p = _ from div_mul_cancel₀ _ hp.ne')
    rw [←he,ae_iff,Adjacent.rescaled,Measure.smul_apply,smul_eq_mul,mul_eq_zero,
      or_iff_right (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hb hp)),←ae_iff] at hu
    exact hu
  have ha : ∀ᵐ x ∂centered T a p, x ≤ leftSignal T p-l :=
    hs w.order (translate_upper l (ae_mono (cell_upper ht w.order) (west_limit ht p)))
  have hc : ∀ᵐ x ∂centered T a p, T a-l ≤ x :=
    hs w.order (translate_lower l (ae_mono (cell_lower ht w.order) (east_limit ht a)))
  have hd := hs v.order (translate_upper l (ae_mono (cell_upper ht v.order) (west_limit ht q)))
  have he := hs v.order (translate_lower l (ae_mono (cell_lower ht v.order) (east_limit ht p)))
  dsimp only
  rw [turn_twice ht]
  filter_upwards [hd,he] with y hy hy'
  filter_upwards [ha,hc] with x hx hx'
  exact ⟨by linarith only [hy',hx,w.jump],
    by linarith only [hy',hx,w.deviation.2,v.deviation.1],
    by linarith only [hy,hx',w.deviation.1,v.deviation.2]⟩

variable [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]

theorem corner_negative (h : enclosed ρ l) (k : enclosed ξ l)
    (hb : 0 < b) (hj : 0 < j) (hg : 4.2 ≤ g)
    (hs : ∀ᵐ y ∂ξ, ∀ᵐ x ∂ρ, 4.2 ≤ y-x ∧ y-x ∈ Icc (g-1) (g+1)) :
    (∫ y, max (-realForce ρ ξ b j y) 0) ≤ chargePrice g b j := by
  letI := weight_finite ρ b
  letI := weight_finite ξ j
  let U := Adjacent.rescaled ρ b 1
  let V := Adjacent.rescaled ξ j 1
  have h₀ : 0 < U.real univ := by rw [weight_total _ hb];exact hb
  have hl : U ≤ U+V := le_add_of_nonneg_right bot_le
  have hr : V ≤ U+V := le_add_of_nonneg_left bot_le
  have h₁ (y : ℝ) : 0 < density (U+V) y :=
    (density_nonempty h₀ y).trans_le (density_increasing hl y)
  have h₂ : ∀ᵐ y ∂V, ∀ᵐ x ∂U, 4.2 ≤ y-x ∧ y-x ∈ Icc (g-1) (g+1) :=
    (scaled_ae hj).mpr (hs.mono fun _ hm => (scaled_ae hb).mpr hm)
  have h₃ := incident_negative (U+V) (density_increasing hl) (density_increasing hr) h₁ hg h₂
  have he (y : ℝ) : realForce ρ ξ b j y = pairSum (U+V) U V y / 0.08 := by
    simpa only [mul_one] using (normalized_pair h k hb hj zero_lt_one y).symm
  simp_rw [he,scaled_negative _ (show (0:ℝ) < 0.08 by norm_num)]
  rw [integral_div]
  unfold U V at h₃
  rw [weight_total _ hb,weight_total _ hj] at h₃
  exact h₃

theorem corner_int (h : enclosed ρ l) (k : enclosed ξ l)
    (hb : 0 < b) (hj : 0 < j) (hj' : j ≤ 1) :
    Integrable (realForce ρ ξ b j) := by
  have hB := force_band h k hb hj hj'
  have hi := (hB.bound 0 (base_line hB)).1
  simp only [Complex.ofReal_zero,zero_mul,add_zero,force_real h k] at hi
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
    Complex.reCLM.integrable_comp hi

theorem positive_weaker (ρ ξ : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
    (hb : 0 < b) (hj : 0 < j) (hB : b ≤ B) (hJ : j ≤ J) (y : ℝ) :
    max (realForce ρ ξ b j y) 0 ≤ max (realForce ρ ξ B J y) 0 := by
  change positive ρ ξ b j y ≤ positive ρ ξ B J y
  rw [positive_ratio ρ ξ hb hj,positive_ratio ρ ξ (hb.trans_le hB) (hj.trans_le hJ)]
  exact mul_le_mul_of_nonneg_right
    (masses_mono hb hj (Zpos ρ y) (Zpos ξ y) hB hJ) (le_max_right ..)

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankBounds.lean
section
/-! Lower and upper signed forces obtained from distinct masses.
Only the positive part is monotone in the two masses. The upper estimate
charges the negative part of the upper model. The lower estimate
charges the negative part of the true policy. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete Adjacent.Screened
set_option maxRecDepth 50000
set_option maxHeartbeats 9900000
set_option Elab.async false
set_option autoImplicit false
variable {F A K : ℝ → ℝ} {x z : ℝ}
variable {T : ℝ → ℝ} {a p q b j m g D d ℓ r : ℝ}

theorem signed_rectangle (hf : Integrable F) (ha : Integrable A)
    (hm : ∀ y ∈ Icc x z, max (F y) 0 ≤ max (A y) 0) :
    (∫ y, F y) - (∫ y, max (-A y) 0) -
      (∫ y in Iio x, max (F y) 0) - (∫ y in Ioi z, max (F y) 0) ≤ (∫ y, A y) := by
  let f := fun y => max (F y) 0
  let l := (Iio x).indicator f
  let u := (Ioi z).indicator f
  let n := fun y => max (-A y) 0
  have hn : Integrable n := ha.neg.sup (integrable_zero ..)
  have hi : Integrable f := hf.sup (integrable_zero ..)
  have hl : Integrable l := hi.indicator measurableSet_Iio
  have hu : Integrable u := hi.indicator measurableSet_Ioi
  have hf' (y : ℝ) : 0 ≤ f y := le_max_right ..
  have hn' (y : ℝ) : -A y ≤ n y := le_max_left ..
  have hl' (y : ℝ) : 0 ≤ l y := indicator_nonneg (fun _ _ => hf' _) _
  have hu' (y : ℝ) : 0 ≤ u y := indicator_nonneg (fun _ _ => hf' _) _
  have hy (y : ℝ) : F y-n y-l y-u y ≤ A y := by
    rcases lt_or_ge y x with h|h
    · have ht : F y ≤ l y := by
        unfold l
        rw [indicator_of_mem (mem_Iio.mpr h)]
        exact le_max_left ..
      linarith only [ht,hu' y,hn' y]
    rcases lt_or_ge z y with h'|h'
    · have ht : F y ≤ u y := by
        unfold u
        rw [indicator_of_mem (mem_Ioi.mpr h')]
        exact le_max_left ..
      linarith only [ht,hl' y,hn' y]
    have hh : F y ≤ A y+n y :=
      (le_max_left _ _).trans ((hm y ⟨h,h'⟩).trans
        (max_le (le_add_of_nonneg_right (le_max_right ..)) (by linarith only [hn' y])))
    linarith only [hh,hl' y,hu' y]
  have hw := integral_mono (((hf.sub hn).sub hl).sub hu) ha hy
  rw [integral_sub' ((hf.sub hn).sub hl) hu,integral_sub' (hf.sub hn) hl,
    integral_sub' hf hn] at hw
  unfold l u at hw
  rw [integral_indicator measurableSet_Iio,integral_indicator measurableSet_Ioi] at hw
  exact hw

theorem signed_ceiling (hf : Integrable F) (ha : Integrable A) (hk : Integrable K)
    (hm : ∀ y, A y ≤ max (F y) 0 + K y) :
    (∫ y, A y) ≤ (∫ y, F y)+(∫ y, max (-F y) 0)+(∫ y, K y) := by
  let n := fun y => max (-F y) 0
  have hn : Integrable n := hf.neg.sup (integrable_zero ..)
  have hh (y : ℝ) : max (F y) 0 ≤ F y+n y :=
    max_le (le_add_of_nonneg_right (le_max_right ..))
      (by have h : -F y ≤ n y := le_max_left ..; linarith only [h])
  have hw := integral_mono ha ((hf.add hn).add hk)
    (fun y => (hm y).trans (add_le_add (hh y) le_rfl))
  rw [integral_add' (hf.add hn) hk,integral_add' hf hn] at hw
  exact hw

def mesh (T : ℝ → ℝ) (a p q b j : ℝ) :=
  let g := μ T p q-μ T a p
  finiteMesh g (realForce (centered T a p)
    (Adjacent.turn (Adjacent.turn (centered T p q) 0) g) b j)

theorem raised_lower (ht : T ∈ classical.canonical)
    (w : Window T a p) (v : Window T p q)
    (hg : μ T p q-μ T a p ∈ Icc (4.2:ℝ) 12.1) (hp : p ≤ 34.5)
    (hd : 4.2 ≤ d) (hd' : d ≤ T p-leftSignal T p)
    (hD : 8.4 ≤ D) (hl : D ≤ T p-leftSignal T a) (hr : D ≤ T q-leftSignal T p)
    (hb : 0 < b) (hj : 0 < j) (hb' : b ≤ priorRatio a p) (hj' : j ≤ 1-ratioQ p q) :
    let g := μ T p q-μ T a p
    mesh T a p q b j -
      contactLoss g (priorRatio a p) (1-ratioQ p q) d - exteriorLoss p D -
      outsidePrice j g - outsidePrice b g - 10^(-11:ℤ) ≤ averageForce classical T p := by
  letI := w.probability ht
  letI := v.probability ht
  let g := μ T p q-μ T a p
  let U := centered T a p
  let V := Adjacent.turn (centered T p q) 0
  let F := realForce U (Adjacent.turn V g) b j
  have h := w.narrow ht
  have hu : Narrow U 0.011 := ⟨h.strip,h.zero,h.variance.trans (by norm_num)⟩
  have hv : Narrow V 0.011 := narrow_turn (v.narrow ht)
  have h₀ : g ∈ Icc (0:ℝ) 12.1 := ⟨(by norm_num : (0:ℝ) ≤ 4.2).trans hg.1,hg.2⟩
  obtain ⟨hs,hs'⟩ := signals_span h₀ hu.limit (turn_limit hv g)
  have hB := hb'.trans (coefficient_range w hp).2
  have hJ := hj'.trans (posterior_range v).2
  have hf : Integrable F := corner_int hs hs' hb hj hJ
  obtain ⟨hi,he⟩ := signed_int ht p (μ T a p)
  have h₁ := positive_left hu hv hb hj hg.1 hg.2
  have h₂ := positive_right hu hv hb hj hg.1 hg.2
  have h₃ := (abs_lt.mp (finite_trapezoid hb hj hB hJ h₀ hu.limit (turn_limit hv g))).2
  have h₄ := signed_negative_total ht w v hd hd' hD hl hr
  have hm := signed_middle ht w v
  dsimp only at hm
  rw [force_model ht w v hg hp] at hm
  have h₅ := signed_rectangle hf hi (x:=Adjacent.margin g) (z:=g-Adjacent.margin g)
    (fun y hy => (positive_weaker U (Adjacent.turn V g) hb hj hb' hj' y).trans
      (max_le_max (hm y hy) le_rfl))
  rw [he] at h₅
  dsimp only [mesh,g,F,U,V] at h₁ h₂ h₃ h₅ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem raised_upper (ht : T ∈ classical.canonical)
    (w : Window T a p) (v : Window T p q)
    (hg : μ T p q-μ T a p ∈ Icc (4.2:ℝ) 12.1) (hp : p ≤ 34.5)
    (hm : m < a) (hm' : 4.2 ≤ T m-leftSignal T m) (hₐ : 4.2 ≤ T a-leftSignal T a)
    (hl : ℓ-0.5 ≤ μ T a p-leftSignal T a) (hr : r-0.5 ≤ T q-μ T p q)
    (hb : priorRatio a p ≤ b) (hj : 1-ratioQ p q ≤ j) (hb' : b ≤ 7*10^6) (hj' : j ≤ 1) :
    averageForce classical T p ≤ mesh T a p q b j +
      chargePrice (μ T p q-μ T a p) b j + remotePrice T m a p q ℓ r + 10^(-11:ℤ) := by
  letI := w.probability ht
  letI := v.probability ht
  let g := μ T p q-μ T a p
  let U := centered T a p
  let V := Adjacent.turn (centered T p q) 0
  let F := realForce U (Adjacent.turn V g) b j
  have h := w.narrow ht
  have hu : Narrow U 0.011 := ⟨h.strip,h.zero,h.variance.trans (by norm_num)⟩
  have hv : Narrow V 0.011 := narrow_turn (v.narrow ht)
  have h₀ : g ∈ Icc (0:ℝ) 12.1 := ⟨(by norm_num : (0:ℝ) ≤ 4.2).trans hg.1,hg.2⟩
  obtain ⟨hs,hs'⟩ := signals_span h₀ hu.limit (turn_limit hv g)
  have hb₀ := (coefficient_range w hp).1
  have hj₀ := (posterior_range v).1
  have hB := hb₀.trans_le hb
  have hJ := hj₀.trans_le hj
  have hf : Integrable F := corner_int hs hs' hB hJ hj'
  obtain ⟨hi,he⟩ := signed_int ht p (μ T a p)
  obtain ⟨hk,hk'⟩ := external_int ht w v hm hm' hₐ hl hr
  have h₁ := (abs_lt.mp (finite_trapezoid hB hJ hb' hj' h₀ hu.limit (turn_limit hv g))).1
  have h₂ := corner_negative hs hs' hB hJ hg.1 (incident_support ht w v)
  have hf' (y : ℝ) : signed T p (μ T a p) y ≤
      max (F y) 0 + external T m a p q (y+μ T a p) := by
    refine (point_contrast ht hm w v y).2.trans (add_le_add ?_ le_rfl)
    have hp' : F₀ T a p q y + max (-F₀ T a p q y) 0 ≤ max (F₀ T a p q y) 0 := by
      rcases le_total 0 (F₀ T a p q y) with h'|h'
      · rw [max_eq_right (neg_nonpos.mpr h'),max_eq_left h',add_zero]
      rw [max_eq_left (neg_nonneg.mpr h'),max_eq_right h',add_neg_cancel]
    refine hp'.trans ?_
    rw [force_model ht w v hg hp]
    exact positive_weaker U (Adjacent.turn V g) hb₀ hj₀ hb hj y
  have h₃ := signed_ceiling hf hi (hk.comp_add_right (μ T a p)) hf'
  rw [he,integral_add_right_eq_self (external T m a p q) (μ T a p)] at h₃
  dsimp only [mesh,g,F,U,V] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,hk']

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
-- V14RankActualCorners.lean
section
/-! The two endpoint evaluations of the numerical table need not use
the true masses. This estimate retains the three distinct upper
allowances and the smaller, purely negative lower allowance. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxRecDepth 50000
set_option maxHeartbeats 10500000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a p q m b j B J g ℓ r : ℝ}

def exteriorPrice (m a p q g ℓ r : ℝ) :=
  let L := separation g ℓ
  let R := separation g r
  omittedMass (priorRatio m a*(1+priorRatio a p)) L +
    omittedMass (1/Q₀ p) (L+4.2) +
    omittedMass (priorRatio a p*ratioQ p q) R

theorem remote_upper (ht : T ∈ classical.canonical) (hm : m < a) (ha : a < p)
    (q ℓ r : ℝ) :
    remotePrice T m a p q ℓ r ≤ exteriorPrice m a p q (μ T p q-μ T a p) ℓ r := by
  obtain ⟨h₁,h₂,h₃⟩ := mass_products (q:=q) ht hm ha
  have hd : 8.4 ≤ separation (μ T p q-μ T a p) ℓ := le_max_left ..
  exact add_le_add (add_le_add (omitted_compare hd h₁.le)
    (omitted_compare (by linarith only [hd]) h₂)) (omitted_compare (le_max_left ..) h₃.le)

def ceiling (T : ℝ → ℝ) (m a p q ℓ r B J : ℝ) :=
  let g := μ T p q-μ T a p
  mesh T a p q B J + chargePrice g B J + exteriorPrice m a p q g ℓ r + 10^(-11:ℤ)

def basement (T : ℝ → ℝ) (a p q ℓ r b j : ℝ) :=
  let g := μ T p q-μ T a p
  let D := min (separation g ℓ) (separation g r)
  mesh T a p q b j - contactLoss g (priorRatio a p) (1-ratioQ p q) (baseJump p g) -
    exteriorLoss p D - outsidePrice j g - outsidePrice b g - 10^(-11:ℤ)

theorem physical_corners (ht : T ∈ classical.canonical) (ho : Orientations classical)
    (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hb : 0 < b) (hj : 0 < j) (hB : B ≤ 7*10^6) (hJ : J ≤ 1)
    (hb' : priorRatio a p ∈ Icc b B) (hj' : 1-ratioQ p q ∈ Icc j J) :
    let m := leftN ht a
    let ℓ := μ T a p-μ T m a
    let r := rightGap ht p q
    averageForce classical T p ∈ Icc (basement T a p q ℓ r b j)
      (ceiling T m a p q ℓ r B J) := by
  obtain ⟨w,v⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  obtain ⟨hₘ,hma⟩ := leftN_spec ht a
  have hu := hn.1.le.trans hw.2
  have hv : -a ≤ 34.5 := by linarith only [hw.1,w.width]
  have hₘ' := ray_jump ht ho hc he (hma.1.le.trans hu) hv hₘ ha hma
  have ha' := ray_jump ht ho hc he hu (by linarith only [hw.1]) ha hp hn
  have hl := preceding_support ht ho hc he hu hv hₘ ha hma
  have hr := following_support ht ho hc he hw hp hq hm
  have hg := (base_box ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm).2.2.2
  let g := μ T p q-μ T a p
  let m := leftN ht a
  let ℓ := μ T a p-μ T m a
  let r := rightGap ht p q
  let D := min (separation g ℓ) (separation g r)
  have hl' : ℓ-0.5 ≤ μ T a p-leftSignal T a := by
    unfold ℓ m
    linarith only [hl]
  have hd : 4.2 ≤ baseJump p g := by
    apply le_max_of_le_left
    split <;> norm_num
  have hd' : baseJump p g ≤ T p-leftSignal T p :=
    jump_box ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have hD : 8.4 ≤ D := le_min (le_max_left ..) (le_max_left ..)
  have h₁ : D ≤ T p-leftSignal T a := (min_le_left ..).trans (west_distance w v ha'.le hl')
  have h₂ : D ≤ T q-leftSignal T p := (min_le_right ..).trans (east_distance w v hr)
  have h₃ := raised_upper ht w v hg hw.2 hma.1 hₘ'.le ha'.le hl' hr hb'.2 hj'.2 hB hJ
  exact ⟨raised_lower ht w v hg hw.2 hd hd' hD h₁ h₂ hb hj hb'.1 hj'.1,
    h₃.trans (add_le_add (add_le_add le_rfl (remote_upper ht hma.1 hn.1 q ℓ r)) le_rfl)⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData

end
end
