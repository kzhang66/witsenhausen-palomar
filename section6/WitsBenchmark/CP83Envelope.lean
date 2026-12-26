/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP76ArcAnchor
public import WitsBenchmark.CP51CellE
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.First
set_option maxHeartbeats 16000000
set_option maxRecDepth 50000
set_option Elab.async false
set_option autoImplicit false

variable {J : ℝ → ℝ} {F D : ℝ → ℝ → ℝ} {s : Set ℝ} {x y : ℝ}

/-- A fixed decoder taken from either endpoint gives a secant bound. -/
theorem two_tangents (hxy : x<y) (hx : x ∈ s) (hy : y ∈ s)
    (hd : ∀ a ∈ s, ∀ t, HasDerivAt (F a) (D a t) t)
    (he : ∀ a ∈ s, J a = F a a)
    (hu : ∀ a ∈ s, ∀ t ∈ s, J t ≤ F a t) :
    ∃ b ∈ Ioo x y, ∃ c ∈ Ioo x y, D y b ≤ _root_.slope J x y ∧ _root_.slope J x y ≤ D x c := by
  obtain ⟨b,hb,eb⟩ := exists_hasDerivAt_eq_slope (F y) (D y) hxy
    (fun t _ => (hd y hy t).continuousAt.continuousWithinAt) (fun t _ => hd y hy t)
  obtain ⟨c,hc,ec⟩ := exists_hasDerivAt_eq_slope (F x) (D x) hxy
    (fun t _ => (hd x hx t).continuousAt.continuousWithinAt) (fun t _ => hd x hx t)
  refine ⟨b,hb,c,hc,?_⟩
  rw [eb,ec,slope_def_field]
  constructor
  · exact div_le_div_of_nonneg_right
      (sub_le_sub (he y hy).ge (hu y hy _ hx)) (sub_nonneg.mpr hxy.le)
  exact div_le_div_of_nonneg_right
    (sub_le_sub (hu x hx _ hy) (he x hx).ge) (sub_nonneg.mpr hxy.le)

/-- The differentiability of the minimized price follows from joint
continuity of the derivative of the price with the decoder frozen. -/
theorem envelope (hs : s ∈ 𝓝 x)
    (hd : ∀ a ∈ s, ∀ t, HasDerivAt (F a) (D a t) t)
    (he : ∀ a ∈ s, J a = F a a)
    (hu : ∀ a ∈ s, ∀ t ∈ s, J t ≤ F a t)
    (hc : ContinuousAt (Function.uncurry D) (x,x)) :
    HasDerivAt J (D x x) x := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hl⟩ := Metric.continuousAt_iff.mp hc ε hε
  have close (a t : ℝ) (ha : dist a x < δ) (ht : dist t x < δ) :
      |D a t-D x x| < ε := by
    have hh := @hl (a,t) (by rw [Prod.dist_eq];exact max_lt ha ht)
    rw [Real.dist_eq] at hh
    exact hh
  have step {u v : ℝ} (h : u<v) (h₁ : u ∈ s) (h₂ : v ∈ s)
      (hu' : dist u x < δ) (hv' : dist v x < δ) :
      dist (_root_.slope J u v) (D x x) < ε := by
    obtain ⟨b,hb,c,hc',hb',hc''⟩ := two_tangents h h₁ h₂ hd he hu
    have near (t : ℝ) (ht : t ∈ Ioo u v) : dist t x < δ := by
      rw [Real.dist_eq,abs_lt] at hu' hv' ⊢
      exact ⟨by linarith only [hu'.1,ht.1],by linarith only [hv'.2,ht.2]⟩
    have ha := abs_lt.mp (close _ _ hv' (near _ hb))
    have ht := abs_lt.mp (close _ _ hu' (near _ hc'))
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith only [ha.1,hb'],by linarith only [ht.2,hc'']⟩
  have hx := mem_of_mem_nhds hs
  have ex : dist x x < δ := by simpa using hδ
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hs,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)] with y hne hy hy'
  change y ≠ x at hne
  rcases lt_or_gt_of_ne hne with h|h
  · rw [slope_comm]
    exact step h hy hx hy' ex
  exact step h hx hy ex hy'
end Wits.Gaussian.V14.Outer.Arc.First
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

variable {a θ y : ℝ}

def insidePhase := {a : ℝ | Allowed a ∧ |argument a| < 1.05}

theorem inside_open : IsOpen insidePhase := by
  have hc : Continuous argument := by unfold argument; fun_prop
  have hf : IsOpen {t : ℝ | Allowed t} := by
    unfold Allowed
    rw [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      ((short_cont i.succ).continuous.sub (short_cont i.castSucc).continuous)
  exact hf.inter (isOpen_lt hc.abs continuous_const)

theorem arc_interior (ht : θ ∈ Icc (0:ℝ) (phase+0.070)) : θ ∈ insidePhase := by
  have h : |argument θ| < 1.045 := by
    rw [argument,abs_lt]
    unfold phase at ht
    obtain ⟨h₁,h₂⟩ := ht
    constructor
    · rw [lt_sub_iff_add_lt,lt_div_iff₀ (by norm_num)]
      linarith only [h₁]
    rw [sub_lt_iff_lt_add,div_lt_iff₀ (by norm_num)]
    linarith only [h₂]
  refine ⟨fun i => ?_,h.trans (by norm_num)⟩
  have hh := (Interpolation.Bernstein.Tables.real_target h.le).length i
  have hw : 352 ≤ Interpolation.Bernstein.Tables.target12 i := by
    unfold Interpolation.Bernstein.Tables.target12
    split <;> decide
  have hv : (1:ℝ) < (Interpolation.Bernstein.Tables.target12 i:ℝ)/100 := by
    have hw' := (Nat.cast_le (α:=ℝ)).mpr hw
    push_cast at hw'
    linarith only [hw']
  exact hv.trans hh.1

theorem phase_value (ha : a ∈ insidePhase) (i : Fin 12) (z : ℝ) (hz : |z| ≤ 1) :
    |V i a z| ≤ 50 := by
  have h := (Interpolation.Bernstein.Tables.arc_controls ha.2.le i).signal z hz
  have hs : |(1+argument a)*Interpolation.pin/2| ≤ 3.4 := by
    obtain ⟨hl,hr⟩ := abs_lt.mp ha.2
    rw [Interpolation.pin,abs_le]
    constructor <;> linarith only [hl,hr]
  exact (abs_le.mpr (show -(50:ℝ) ≤ V i a z ∧ V i a z ≤ 50 by
    unfold V
    constructor <;> linarith only [(abs_lt.mp h).1,(abs_lt.mp h).2,
      (abs_le.mp hs).1,(abs_le.mp hs).2]))

theorem decoder_coordinates (ha : Allowed a) (i : Fin 12) (g : ℝ → ℝ) :
    (∫ x in (V13.Flow.left (C a i) 0)..(V13.Flow.right (C a i) 0),
      g (V13.Flow.val (C a i) 0 x) * dens classical x) =
    ∫ z in (-1:ℝ)..1, span i a * (g (V i a z) * dens classical (X i a z)) := by
  let F := fun x => g (V13.Flow.val (C a i) 0 x) * dens classical x
  have hn : span i a ≠ 0 := by unfold span; linarith only [ha i]
  have hl : span i a*(-1)+mid i a = short a i.castSucc := by unfold span mid; ring
  have hr : span i a*1+mid i a = short a i.succ := by unfold span mid; ring
  have he : (∫ z in (-1:ℝ)..1, span i a * F (span i a*z+mid i a)) =
      ∫ x in short a i.castSucc..short a i.succ, F x := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add F hn,hl,hr,
      smul_eq_mul,mul_inv_cancel_left₀ hn]
  rw [←(blocks a).left,←(blocks a).right]
  refine he.symm.trans (intervalIntegral.integral_congr ?_)
  intro z _
  have he' : 2*(X i a z-short a i.castSucc)/(short a i.succ-short a i.castSucc)-1 = z := by
    have hp : short a i.succ-short a i.castSucc ≠ 0 := by linarith only [ha i]
    rw [sub_eq_iff_eq_add,div_eq_iff hp]
    unfold X span mid
    ring
  simp only [F,C,fixedState,state,V13.Flow.val,zero_mul,add_zero]
  change span i a * (g (u (short a) cells (argument a) i (X i a z)) *
    dens classical (X i a z)) = _
  rw [u,he']
  rfl

def integrateSite (g : ℝ → ℝ) (p : ℝ × ℝ) (i : Fin 12) :=
  ∫ z in (-1:ℝ)..1, span i p.1 * (g (V i p.1 z) *
    V13.Flow.gauss (p.2 - V i p.1 z) * dens classical (X i p.1 z))

theorem site_continuous {g : ℝ → ℝ} (hg : Continuous g) (i : Fin 12) :
    Continuous (fun p => integrateSite g p i) := by
  have hx : Continuous (Function.uncurry (X i)) := by
    have hl := (short_cont i.castSucc).continuous
    have hr := (short_cont i.succ).continuous
    have hl' := hl.comp (continuous_fst (X:=ℝ) (Y:=ℝ))
    have hr' := hr.comp (continuous_fst (X:=ℝ) (Y:=ℝ))
    exact (((hr'.sub hl').div_const 2).mul continuous_snd).add ((hr'.add hl').div_const 2)
  have hw : Continuous (span i) :=
    ((short_cont i.succ).continuous.sub (short_cont i.castSucc).continuous).div_const _
  have hV := (V_smooth i).continuous
  have hd : Continuous (dens classical) := continuous_dens rfl
  have hq : Continuous V13.Flow.gauss := by unfold V13.Flow.gauss; fun_prop
  unfold integrateSite
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hproj : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2)) := by fun_prop
  have hv := hV.comp hproj
  exact (hw.comp (continuous_fst.fst)).mul (((hg.comp hv).mul
    (hq.comp (continuous_fst.snd.sub hv))).mul (hd.comp (hx.comp hproj)))

theorem decode_total (ha : Allowed a) (y : ℝ) :
    V13.Flow.total (C a) (dens classical) y 0 0 =
    ∑ i : Fin 12, integrateSite (fun _ => 1) (a,y) i := by
  unfold V13.Flow.total
  apply Finset.sum_congr rfl
  intro i _
  simpa only [V13.Flow.slab,V13.Flow.density,V13.Flow.zed,zero_mul,add_zero,
    integrateSite,one_mul] using decoder_coordinates ha i (fun v => V13.Flow.gauss (y-v))

theorem decode_linear (ha : Allowed a) (y : ℝ) :
    V13.Flow.linear (C a) (dens classical) y 0 0 0 =
    ∑ i : Fin 12, integrateSite id (a,y) i := by
  unfold V13.Flow.linear
  apply Finset.sum_congr rfl
  intro i _
  simpa only [V13.Flow.slab,V13.Flow.inside,V13.Flow.density,V13.Flow.zed,zero_mul,
    add_zero,sub_zero,integrateSite,id_eq,mul_assoc] using
    decoder_coordinates ha i (fun v => v*V13.Flow.gauss (y-v))

theorem joint_receiver (ha : a ∈ insidePhase) (y : ℝ) :
    ContinuousAt (Function.uncurry receiver) (a,y) := by
  have hn := V13.Flow.strictly_positive (C a) (continuous_dens rfl) positive y 0 0 (ordered_at ha.1)
  rw [decode_total ha.1] at hn
  have h₁ : Continuous (fun p => ∑ i : Fin 12, integrateSite id p i) :=
    continuous_finsetSum _ (fun i _ => site_continuous continuous_id i)
  have h₂ : Continuous (fun p => ∑ i : Fin 12, integrateSite (fun _ => 1) p i) :=
    continuous_finsetSum _ (fun i _ => site_continuous continuous_const i)
  apply (h₁.continuousAt.div h₂.continuousAt hn.ne').congr
  filter_upwards [continuous_fst.continuousAt.eventually (inside_open.mem_nhds ha)] with p hp
  simp only [Function.uncurry,receiver,V13.Flow.postAt,V13.Flow.receiver,
    decode_linear hp.1,decode_total hp.1]
  rfl

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {a v θ : ℝ}

theorem decoder_cap (ha : a ∈ insidePhase) (y : ℝ) : |receiver a y| ≤ 50 := by
  have hn := V13.Flow.strictly_positive (C a) (continuous_dens rfl) positive y 0 0 (ordered_at ha.1)
  rw [receiver,V13.Flow.postAt,V13.Flow.receiver,abs_div,abs_of_pos hn,div_le_iff₀ hn,
      decode_linear ha.1,decode_total ha.1,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  let v := V i a
  let w := fun z => span i a * (V13.Flow.gauss (y-v z) * dens classical (X i a z))
  have hv : Continuous v := (V_smooth i).continuous.comp (continuous_const.prodMk continuous_id)
  have hx : Continuous (X i a) := by unfold X; fun_prop
  have hg : Continuous V13.Flow.gauss := by unfold V13.Flow.gauss;fun_prop
  have hw : Continuous w := continuous_const.mul ((hg.comp (continuous_const.sub hv)).mul
    ((continuous_dens rfl).comp hx))
  have he : integrateSite id (a,y) i = ∫ z in (-1:ℝ)..1, v z*w z := by
    refine intervalIntegral.integral_congr ?_
    intro z _
    simp only [id_eq,w,v]
    ring
  have hd : integrateSite (fun _ => 1) (a,y) i = ∫ z in (-1:ℝ)..1, w z := by
    simp only [integrateSite,one_mul,w,v]
  rw [he,hd,←intervalIntegral.integral_const_mul]
  have hu : (∫ z in (-1:ℝ)..1, ‖v z*w z‖) ≤ ∫ z in (-1:ℝ)..1, 50*w z := by
    apply intervalIntegral.integral_mono_on (by norm_num) ((hv.mul hw).norm.intervalIntegrable _ _)
      ((continuous_const.mul hw).intervalIntegrable _ _)
    intro z hz
    have hh : 0 < w z := by
      unfold w
      have hp : 0 < span i a := by unfold span;linarith only [ha.1 i]
      rw [V13.Flow.gauss_eq]
      exact mul_pos hp (mul_pos (gaussianPDFReal_pos _ _ _ (by norm_num)) (positive _))
    erw [Real.norm_eq_abs,abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_right (phase_value ha i z (abs_le.mpr hz)) hh.le
  refine le_trans ?_ hu
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),←Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

theorem cap_growth (ha : a ∈ insidePhase) (y : ℝ) : |receiver a y| ≤ 2*|y|+50 := by
  linarith only [decoder_cap ha y,abs_nonneg y]

theorem moving_gap (ha : a ∈ insidePhase) (v z : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => p.2-receiver p.1 (p.2+z)) (a,v) :=
  continuous_snd.continuousAt.sub
    (ContinuousAt.comp (g:=Function.uncurry receiver) (f:=fun p : ℝ × ℝ => (p.1,p.2+z))
      (joint_receiver ha (v+z)) (by fun_prop))

theorem moving_grid (ha : a ∈ insidePhase) (v : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,v), p.1 ∈ insidePhase ∧ |p.2-v|<1 := by
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,v), p.1 ∈ insidePhase :=
    continuous_fst.continuousAt.eventually (inside_open.mem_nhds ha)
  exact he.and ((isOpen_lt (continuous_snd.sub continuous_const).abs
    continuous_const).mem_nhds (by simp))

theorem joint_risk (ha : a ∈ insidePhase) (v : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => R (receiver p.1) p.2) (a,v) := by
  refine continuousAt_of_dominated (μ:=gaussianReal 0 1)
    (F:=fun p : ℝ × ℝ => fun z => (p.2-receiver p.1 (p.2+z))^2)
    ?_ ?_ (major_integrable (3*(|v|+1)+50)) (.of_forall fun z => (moving_gap ha v z).pow 2)
  · filter_upwards [moving_grid ha v] with p hp
    exact (R_integrable (receiver_cont hp.1.1) (by norm_num) (cap_growth hp.1) _).aestronglyMeasurable
  filter_upwards [moving_grid ha v] with p hp
  exact .of_forall fun z => risk_envelope (by norm_num) (cap_growth hp.1) _ _ z hp.2

theorem joint_force (ha : a ∈ insidePhase) (v : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => V13.Flow.rowSlope 0 (receiver p.1) 0 p.2) (a,v) := by
  let A := |v|+1+50
  have hp : 1 ≤ A := by unfold A;linarith only [abs_nonneg v]
  have hg (p : ℝ × ℝ) :
      V13.Flow.rowSlope 0 (receiver p.1) 0 p.2 =
        ∫ z, V13.Flow.rowI (C p.1) (dens classical) p.2 0 0 z := by
    simpa only [receiver,zero_mul,add_zero,zero_add] using
      V13.Flow.row_shift (C p.1) (dens classical) p.2 0 0 0 0
  simp_rw [hg]
  refine continuousAt_of_dominated
    (F:=fun p : ℝ × ℝ => V13.Flow.rowI (C p.1) (dens classical) p.2 0 0)
    ?_ ?_ (V13.Flow.abs_int A) ?_
  · filter_upwards [moving_grid ha v] with p h
    exact (V13.Flow.column_cont (continuous_dens rfl) positive (ordered_at h.1.1) p.2 0).1.aestronglyMeasurable
  · filter_upwards [moving_grid ha v] with p h
    apply Eventually.of_forall
    intro z
    have he : |V13.Flow.gap (C p.1) (dens classical) p.2 0 0 z| ≤ A := by
      simp only [V13.Flow.gap,mul_zero,add_zero,zero_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ (decoder_cap h.1 _))
      have h₁ := abs_add_le (p.2-v) v
      rw [sub_add_cancel] at h₁
      linarith only [h₁,h.2]
    exact (V13.Flow.gaussian_bounds (z:=z) (H:=0) hp he
      (by rw [abs_zero];exact mul_nonneg (by linarith) (by positivity))).1
  apply Eventually.of_forall
  intro z
  have he : ContinuousAt (fun p : ℝ × ℝ => V13.Flow.gap (C p.1) (dens classical) p.2 0 0 z)
      (a,v) := by
    simp only [V13.Flow.gap,add_zero,mul_zero,zero_mul]
    exact moving_gap ha v z
  exact (he.mul (continuousAt_const.add
    ((he.mul continuousAt_const).div_const _))).mul continuousAt_const

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {a v θ : ℝ}

def kernelWeight (i : Fin 12) (p : ℝ × ℝ) := span i p.1 * dens classical (X i p.1 p.2)
def kernelEffort (i : Fin 12) (p : ℝ × ℝ) :=
  kernelWeight i p * (0.04*(V i p.1 p.2-X i p.1 p.2)^2)
def velocityPart (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ g p ((1:ℝ),(0:ℝ))

theorem kernel_smooth (i : Fin 12) :
    ContDiff ℝ 1 (kernelWeight i) ∧ ContDiff ℝ 1 (kernelEffort i) := by
  have hf : ContDiff ℝ 1 (dens classical) := by
    rw [show dens classical = fun x => (Real.sqrt (2*Real.pi))⁻¹/5 * Real.exp (-(x^2)/50)
      from funext (dens_eq rfl)]
    simp only [div_eq_mul_inv]
    exact contDiff_const.mul (Real.contDiff_exp.comp
      ((contDiff_id.pow 2).neg.mul contDiff_const))
  have hl := (short_cont i.castSucc).comp
    (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1) from contDiff_fst)
  have hr := (short_cont i.succ).comp
    (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1) from contDiff_fst)
  have hs : ContDiff ℝ 1 (fun p : ℝ × ℝ => span i p.1) := by
    simp only [span,div_eq_mul_inv]
    exact (hr.sub hl).mul contDiff_const
  have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ => mid i p.1) := by
    simp only [mid,div_eq_mul_inv]
    exact (hr.add hl).mul contDiff_const
  have hx : ContDiff ℝ 1 (Function.uncurry (X i)) := (hs.mul contDiff_snd).add hm
  have hw : ContDiff ℝ 1 (kernelWeight i) := hs.mul (hf.comp hx)
  exact ⟨hw,hw.mul (contDiff_const.mul (((V_smooth i).sub hx).pow 2))⟩

theorem velocity_cont {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (velocityPart g) :=
  (hg.continuous_fderiv (by simpa using le_rfl)).clm_apply continuous_const

theorem velocity_at {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (t z : ℝ) :
    HasDerivAt (fun s => g (s,z)) (velocityPart g (t,z)) t :=
  ((hg.differentiable (by simpa using le_rfl) (t,z)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))

def firstKernel (i : Fin 12) (a : ℝ) (p : ℝ × ℝ) :=
  velocityPart (kernelEffort i) p +
  (velocityPart (kernelWeight i) p * R (receiver a) (V i p.1 p.2) +
    kernelWeight i p * (2 * V13.Flow.rowSlope 0 (receiver a) 0 (V i p.1 p.2) *
      velocityPart (Function.uncurry (V i)) p))

theorem first_kernel_eq (ha : Allowed a) (i : Fin 12) (t z : ℝ) :
    firstKernel i a (t,z) = slopeDensity a i t z := by
  have he : R (receiver a) = V13.Flow.rowPrice 0 (receiver a) 0 := by
    funext v
    rw [translated _ (receiver_cont ha).measurable,V13.Flow.rowPrice,zero_mul,zero_add]
    simp only [V13.Flow.gauss_eq]
  have hr : HasDerivAt (R (receiver a)) (2*V13.Flow.rowSlope 0 (receiver a) 0 (V i t z))
      (V i t z) := by
    rw [he]
    exact V13.Flow.row_gradient (continuous_dens rfl) positive (ordered_at ha) _ _ _
  refine HasDerivAt.unique ?_ (density_derivative ha i t z)
  have h : (fun s => density a i s z) =
      (fun s => kernelEffort i (s,z) + kernelWeight i (s,z) * R (receiver a) (V i s z)) := by
    funext s
    simp only [kernelEffort,kernelWeight,density,row]
    ring
  rw [h]
  have hc : HasDerivAt (fun s => R (receiver a) (V i s z))
      (2*V13.Flow.rowSlope 0 (receiver a) 0 (V i t z) *
        velocityPart (Function.uncurry (V i)) (t,z)) t :=
    HasDerivAt.comp (h₂:=R (receiver a)) (h:=fun s => V i s z) t hr
      (velocity_at (V_smooth i) t z)
  exact (velocity_at (kernel_smooth i).2 t z).add
    ((velocity_at (kernel_smooth i).1 t z).mul hc)

theorem rate_density_continuous (i : Fin 12) (p : (ℝ × ℝ) × ℝ) (hp : p.1.1 ∈ insidePhase) :
    ContinuousAt (fun q : (ℝ × ℝ) × ℝ => slopeDensity q.1.1 i q.1.2 q.2) p := by
  let f := fun q : (ℝ × ℝ) × ℝ => (q.1.2,q.2)
  let g := fun q : (ℝ × ℝ) × ℝ => (q.1.1,V i q.1.2 q.2)
  have hf : Continuous f := by unfold f;fun_prop
  have hg : Continuous g := (continuous_fst.fst).prodMk ((V_smooth i).continuous.comp hf)
  have hc : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => firstKernel i q.1.1 (f q)) p := by
    have hr := (joint_risk hp (g p).2).comp (f:=g) hg.continuousAt
    have hs := (joint_force hp (g p).2).comp (f:=g) hg.continuousAt
    exact ((velocity_cont (kernel_smooth i).2).comp hf).continuousAt.add
      ((((velocity_cont (kernel_smooth i).1).comp hf).continuousAt.mul hr).add
        ((((kernel_smooth i).1.continuous.comp hf).continuousAt).mul
          ((continuousAt_const.mul hs).mul
            ((velocity_cont (V_smooth i)).comp hf).continuousAt)))
  apply hc.congr
  have h : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 p, q.1.1 ∈ insidePhase :=
    continuous_fst.fst.continuousAt.eventually (inside_open.mem_nhds hp)
  exact h.mono fun q hq => first_kernel_eq hq.1 i q.1.2 q.2

def varyingRate (a t : ℝ) := ∑ i : Fin 12, ∫ z in (-1:ℝ)..1, slopeDensity a i t z

theorem rate_continuous (ha : a ∈ insidePhase) (θ : ℝ) :
    ContinuousAt (Function.uncurry varyingRate) (a,θ) := by
  let S := {p : ℝ × ℝ | p.1 ∈ insidePhase}
  have hs : S ∈ 𝓝 (a,θ) := continuous_fst.continuousAt.eventually (inside_open.mem_nhds ha)
  have hc : ContinuousOn (Function.uncurry varyingRate) S := by
    rw [continuousOn_iff_continuous_restrict]
    change Continuous (fun p : S => ∑ i : Fin 12, ∫ z in (-1:ℝ)..1, slopeDensity p.val.1 i p.val.2 z)
    apply continuous_finsetSum
    intro i _
    let g := fun p : S => fun z => slopeDensity p.val.1 i p.val.2 z
    have h : Continuous (Function.uncurry g) := by
      rw [continuous_iff_continuousAt]
      intro p
      let f := fun q : S × ℝ => (q.1.val,q.2)
      exact (rate_density_continuous i (f p) p.1.property).comp (f:=f) (by unfold f;fun_prop)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h _ _
  exact hc.continuousAt hs

theorem rate_at (ha : Allowed a) (t : ℝ) :
    HasDerivAt (price a) (varyingRate a t) t := by
  refine HasDerivAt.sum (u:=Finset.univ) (A:=fun i θ => ∫ z in (-1:ℝ)..1, density a i θ z)
    (fun i _ => ?_)
  have hd : Continuous (Function.uncurry (slopeDensity a i)) :=
    ((density_smooth ha i).continuous_fderiv (by simpa using le_rfl)).clm_apply continuous_const
  exact V13.Flow.fixed_interval (density_smooth ha i).continuous hd (density_derivative ha i) t (-1) 1

theorem exact_price_derivative (ha : a ∈ insidePhase) :
    HasDerivAt (price12 classical) (speedPrice a) a := by
  refine First.envelope (inside_open.mem_nhds ha)
    (F:=price) (D:=varyingRate) (fun _ hs t => rate_at hs.1 t)
    (fun _ hs => actual_cost hs.1) ?_ (rate_continuous ha a)
  intro s hs t ht
  rw [←frozen_cost hs.1 ht.1]
  exact finite_refit (restricted classical (by norm_num : (0:ℝ)<44)) (valid_fit hs.1 t) _

theorem arc_regular (ht : θ ∈ Icc (0:ℝ) (phase+0.070)) :
    DifferentiableAt ℝ InnerPaper.Near.TrialGrid.arcCost θ :=
  (exact_price_derivative (arc_interior ht)).differentiableAt

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
end
