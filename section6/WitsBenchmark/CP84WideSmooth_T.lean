/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP83Envelope
public import WitsBenchmark.CP57Round_T_M
public import WitsBenchmark.CP67Derivative_T
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide13.Decoder
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

variable {θ a : ℝ}

def C (θ : ℝ) := fixedState (Trial.wide θ) cells (argument θ) longSel
def U (θ : ℝ) := assemble (Trial.wide θ) (u (Trial.wide θ) cells (argument θ))
def span (i : Fin 13) (θ : ℝ) := (Trial.wide θ i.succ - Trial.wide θ i.castSucc)/2
def mid (i : Fin 13) (θ : ℝ) := (Trial.wide θ i.succ + Trial.wide θ i.castSucc)/2
def X (i : Fin 13) (θ z : ℝ) := span i θ*z + mid i θ
def V (i : Fin 13) (θ z : ℝ) := trial (cells i) (argument θ) z
def Allowed (θ : ℝ) := ∀ i : Fin 13, 1 < Trial.wide θ i.succ-Trial.wide θ i.castSucc

theorem wide_cont (i : Fin 14) : ContDiff ℝ 1 (fun θ => Trial.wide θ i) := by
  have hh (B : List ℤ) (k : ℕ) : ContDiff ℝ 1 (fun t => evaluate t ordinate k B) := by
    induction B generalizing k with
    | nil => exact contDiff_const
    | cons c B ih => exact ((Common.Shell.cheb_smooth k).mul contDiff_const).add (ih (k+1))
  exact (hh (cuts i) 0).comp (show ContDiff ℝ 1 argument by
    unfold argument
    simp only [div_eq_mul_inv]
    exact (contDiff_id.sub contDiff_const).mul contDiff_const)

theorem valid (hθ : Allowed θ) :
    Grid (C θ) longSel (fun j => Trial.wide θ (idx longSel j)) 0 := by
  have hs : Function.Injective longSel := by
    have h : ∀ i j, longSel i = longSel j → i = j := by decide +kernel
    exact fun i j => h i j
  exact Trial.grid (v:=0) hs (by intro i; norm_num) hθ cells (argument θ) 0

theorem blocks (θ : ℝ) : Moving.Partition 49.4 (C θ) (fun _ => Trial.wide θ) := by
  have hz (i : Fin 14) : speed longSel 0 i = 0 := by rw [speed];split <;> rfl
  refine ⟨fun _ => (wide_ends θ).1,fun _ => (wide_ends θ).2,?_,?_⟩ <;>
    intro t i <;> simp only [V13.Flow.left,V13.Flow.right,V13.Flow.cut,C,fixedState,state,hz,
      mul_zero,add_zero]

theorem initial (θ : ℝ) : signal (C θ) (fun _ => Trial.wide θ) 0 = U θ := by
  unfold signal U
  apply congrArg (assemble (Trial.wide θ))
  funext i y
  simp only [C,fixedState,state,V13.Flow.val,zero_mul,add_zero]

theorem price_law (hθ : Allowed θ) (g : ℝ → ℝ → ℝ)
    (hi : Integrable (fun x => g x (U θ x)) (mu classical 49.4)) :
    (∫ x, g x (U θ x) ∂mu classical 49.4) =
      ∑ i : Fin 13, ∫ z in (-1:ℝ)..1,
        span i θ * (g (X i θ z) (V i θ z) * dens classical (X i θ z)) := by
  let F (i : Fin 13) (x : ℝ) := g x (u (Trial.wide θ) cells (argument θ) i x)
  have hh := Moving.split (valid hθ) (blocks θ) (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    (fun x => g x (U θ x)) F hi (fun _ _ hx => congrArg (g _) (one_cell (valid hθ)
      (blocks θ) (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) hx _))
  rw [hh]
  refine Finset.sum_congr rfl fun i _ => ?_
  let A (x : ℝ) := F i x * dens classical x
  have hn : span i θ ≠ 0 := by unfold span; linarith only [hθ i]
  have hl : span i θ*(-1)+mid i θ = Trial.wide θ i.castSucc := by unfold span mid; ring
  have hr : span i θ*1+mid i θ = Trial.wide θ i.succ := by unfold span mid; ring
  have he : (∫ z in (-1:ℝ)..1, span i θ * A (span i θ*z+mid i θ)) =
      ∫ x in Trial.wide θ i.castSucc..Trial.wide θ i.succ, A x := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add A hn,hl,hr,
      smul_eq_mul,mul_inv_cancel_left₀ hn]
  rw [←(blocks θ).left,←(blocks θ).right]
  refine he.symm.trans (intervalIntegral.integral_congr ?_)
  intro z _
  have hh' : 2*(X i θ z-Trial.wide θ i.castSucc)/(Trial.wide θ i.succ-Trial.wide θ i.castSucc)-1 = z := by
    have hne : Trial.wide θ i.succ-Trial.wide θ i.castSucc ≠ 0 := by linarith only [hθ i]
    rw [sub_eq_iff_eq_add,div_eq_iff hne]
    unfold X span mid
    ring
  change span i θ * (g (X i θ z) (u (Trial.wide θ) cells (argument θ) i (X i θ z)) *
    dens classical (X i θ z)) = _
  rw [u,hh']
  rfl

theorem V_smooth (i : Fin 13) : ContDiff ℝ 1 (Function.uncurry (V i)) := by
  have hh (B : List ℤ) (k : ℕ) : ContDiff ℝ 1 (fun t => evaluate t ordinate k B) := by
    induction B generalizing k with
    | nil => exact contDiff_const
    | cons c B ih => exact ((Common.Shell.cheb_smooth k).mul contDiff_const).add (ih (k+1))
  have ht : ContDiff ℝ 1 (fun p : ℝ × ℝ => argument p.1) := by
    unfold argument
    simp only [div_eq_mul_inv]
    exact (contDiff_fst.sub contDiff_const).mul contDiff_const
  suffices h : ∀ (B : Polynomial) (k : ℕ), ContDiff ℝ 1
      (fun p : ℝ × ℝ => evaluate p.2 (evaluate (argument p.1) ordinate 0) k B) from h (cells i) 0
  intro B
  induction B with
  | nil => exact fun _ => contDiff_const
  | cons c B ih => exact fun k =>
      (((Common.Shell.cheb_smooth k).comp contDiff_snd).mul ((hh c 0).comp ht)).add (ih (k+1))

theorem positive (x : ℝ) : 0 < dens classical x := gaussianPDFReal_pos _ _ _ classical.Vpos

def receiver (a : ℝ) := V13.Flow.postAt (C a) (dens classical) 0

theorem fitted_signal (ha : Allowed a) :
    Gaussian.post ((mu classical 49.4).map (U a)) = receiver a := by
  have hsig : Measurable (U a) := meas _ (fun i => (smooth _ _ _ i).continuous)
  have hh := posterior (by norm_num : (0:ℝ)<49.4) (valid ha) (blocks a)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) classical
  rw [initial] at hh
  refine Eq.trans ?_ hh
  funext y
  rw [conditional_expectation hsig]
  simp only [V13.FixedPath.post,V13.FixedPath.mass,V13.FixedPath.avg,V13.FixedPath.factor,
    V13.FixedPath.bell,V13.FixedPath.atTime,V13.FixedPath.position,zero_mul,add_zero,sub_zero]

theorem ordered_at (ha : Allowed a) (i : Fin 13) :
    V13.Flow.left (C a i) 0 < V13.Flow.right (C a i) 0 :=
  (valid ha).ordered 0 (by norm_num) i

theorem receiver_cont (ha : Allowed a) : Continuous (receiver a) :=
  V13.Flow.posterior_continuous (continuous_dens rfl) positive (ordered_at ha)

theorem receiver_bound (ha : Allowed a) : ∃ B, 0 ≤ B ∧ ∀ y, |receiver a y| ≤ B := by
  obtain ⟨B,_,hd,hh⟩ := V13.Flow.nearby (C a) (continuous_dens (p:=classical) rfl) (ordered_at ha)
  have h := hh _ (Metric.mem_ball_self hd)
  exact ⟨B,zero_le_one.trans h.large,V13.Flow.receiver_bound (continuous_dens rfl) positive h⟩

theorem risk_cont (ha : Allowed a) : ContDiff ℝ 1 (R (receiver a)) := by
  have he : R (receiver a) = V13.Flow.rowPrice 0 (receiver a) 0 := by
    funext v
    rw [translated _ (receiver_cont ha).measurable,V13.Flow.rowPrice,zero_mul,zero_add]
    simp only [V13.Flow.gauss_eq]
  have hd := V13.Flow.row_gradient (continuous_dens rfl) positive (ordered_at ha) 0 0
  rw [he,contDiff_one_iff_deriv]
  refine ⟨fun v => (hd v).differentiableAt,?_⟩
  rw [show deriv (V13.Flow.rowPrice 0 (receiver a) 0) =
    fun v => 2*V13.Flow.rowSlope 0 (receiver a) 0 v from funext (fun v => (hd v).deriv)]
  apply continuous_const.mul
  refine continuous_iff_continuousAt.mpr (fun v => ?_)
  have h := V13.Flow.continuous_slope (continuous_dens rfl) positive (ordered_at ha) 0 0 v
  exact h.comp (f:=fun w : ℝ => ((0:ℝ),w)) (by fun_prop)

def density (a : ℝ) (i : Fin 13) (θ z : ℝ) :=
  span i θ * (row 0.04 (R (receiver a)) (X i θ z) (V i θ z) * dens classical (X i θ z))
def slopeDensity (a : ℝ) (i : Fin 13) (θ z : ℝ) :=
  fderiv ℝ (Function.uncurry (density a i)) (θ,z) ((1:ℝ),(0:ℝ))
def price (a θ : ℝ) := ∑ i : Fin 13, ∫ z in (-1:ℝ)..1, density a i θ z
def speedPrice (a : ℝ) := ∑ i : Fin 13, ∫ z in (-1:ℝ)..1, slopeDensity a i a z

theorem density_smooth (ha : Allowed a) (i : Fin 13) :
    ContDiff ℝ 1 (Function.uncurry (density a i)) := by
  have hf : ContDiff ℝ 1 (dens classical) := by
    rw [show dens classical = fun x => (Real.sqrt (2*Real.pi))⁻¹/5 * Real.exp (-(x^2)/50)
      from funext (dens_eq rfl)]
    simp only [div_eq_mul_inv]
    exact contDiff_const.mul (Real.contDiff_exp.comp
      ((contDiff_id.pow 2).neg.mul contDiff_const))
  have hl := (wide_cont i.castSucc).comp
    (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1) from contDiff_fst)
  have hr := (wide_cont i.succ).comp
    (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1) from contDiff_fst)
  have hs : ContDiff ℝ 1 (fun p : ℝ × ℝ => span i p.1) := by
    simp only [span,div_eq_mul_inv]
    exact (hr.sub hl).mul contDiff_const
  have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ => mid i p.1) := by
    simp only [mid,div_eq_mul_inv]
    exact (hr.add hl).mul contDiff_const
  have hx : ContDiff ℝ 1 (Function.uncurry (X i)) := (hs.mul contDiff_snd).add hm
  have hv := V_smooth i
  exact hs.mul (((contDiff_const.mul ((hv.sub hx).pow 2)).add
    ((risk_cont ha).comp hv)).mul (hf.comp hx))

theorem density_derivative (ha : Allowed a) (i : Fin 13) (θ z : ℝ) :
    HasDerivAt (fun t => density a i t z) (slopeDensity a i θ z) θ := by
  have h := ((density_smooth ha i).differentiable one_ne_zero (θ,z)).hasFDerivAt
  exact h.comp_hasDerivAt θ ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ z))

theorem branch_derivative (ha : Allowed a) (i : Fin 13) :
    HasDerivAt (fun θ => ∫ z in (-1:ℝ)..1, density a i θ z)
      (∫ z in (-1:ℝ)..1, slopeDensity a i a z) a := by
  have hd : Continuous (Function.uncurry (slopeDensity a i)) :=
    ((density_smooth ha i).continuous_fderiv (by simpa using le_rfl)).clm_apply continuous_const
  exact V13.Flow.fixed_interval (density_smooth ha i).continuous hd (density_derivative ha i) a (-1) 1

theorem price_rate (ha : Allowed a) : HasDerivAt (price a) (speedPrice a) a :=
  HasDerivAt.sum (u:=Finset.univ) (A:=fun i θ => ∫ z in (-1:ℝ)..1, density a i θ z)
    (fun i _ => branch_derivative ha i)

theorem valid_fit (ha : Allowed a) (θ : ℝ) : Admissible (mu classical 49.4) (U θ) (receiver a) := by
  obtain ⟨M,h⟩ := signal_data classical (by norm_num : (0:ℝ)<49.4) (C θ)
    (fun _ => Trial.wide θ) 0
  rw [initial] at h
  have hx : ∀ᵐ x ∂mu classical 49.4, |x| ≤ 49.4 := by
    filter_upwards [ae_restrict_mem (μ:=classical.source)
      (measurableSet_Icc (a:=(-49.4:ℝ)) (b:=49.4))] with x hw
    exact abs_le.mpr hw
  obtain ⟨B,_,hB⟩ := receiver_bound ha
  have hm := (receiver_cont ha).measurable
  refine ⟨h.first,hm,?_,finite_estimation (B:=max M B)
    h.first hm (h.bounds.mono fun _ hh => hh.1.trans (le_max_left _ _))
    (fun y => (hB y).trans (le_max_right _ _))⟩
  exact V13.FixedPath.average_integrable (effort_data h (by norm_num) hx)
    (F:=fun w => w.1^2) (by fun_prop)

theorem frozen_cost (ha : Allowed a) (hθ : Allowed θ) :
    J (mu classical 49.4) 0.04 (U θ) (receiver a) = price a θ := by
  have hs := valid_fit ha θ
  rw [finite_J_row hs]
  exact price_law hθ (row 0.04 (R (receiver a)))
    ((hs.effort.const_mul 0.04).add hs.est.integral_prod_left)

theorem actual_cost (ha : Allowed a) : InnerPaper.Near.TrialGrid.wideCost a = price a a := by
  rw [←frozen_cost ha ha,←fitted_signal ha]
  rfl

end Wits.Gaussian.V14.Outer.Wide13.Decoder
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide13.Decoder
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
      ((wide_cont i.succ).continuous.sub (wide_cont i.castSucc).continuous)
  exact hf.inter (isOpen_lt hc.abs continuous_const)

theorem wide_interior (ht : |θ-phase| ≤ 0.12) : θ ∈ insidePhase := by
  have h : |argument θ| < 1.05 := by
    rw [argument,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 0.16),
      div_lt_iff₀ (by norm_num : (0:ℝ) < 0.16)]
    exact ht.trans_lt (by norm_num)
  refine ⟨fun i => ?_,h⟩
  have hh := (Interpolation.Bernstein.Tables.real_wide h.le).length i
  exact lt_trans (by norm_num : (1:ℝ)<((658:ℕ):ℝ)/100) hh.1

theorem phase_value (ha : a ∈ insidePhase) (i : Fin 13) (z : ℝ) (hz : |z| ≤ 1) :
    |V i a z| ≤ 50 := by
  have h := (Interpolation.Bernstein.Tables.wide_controls ha.2.le i).signal z hz
  obtain ⟨hl,hu⟩ := abs_lt.mp ha.2
  unfold V
  rw [abs_le]
  constructor <;> linarith only [(abs_lt.mp h).1,(abs_lt.mp h).2,hl,hu]

theorem decoder_coordinates (ha : Allowed a) (i : Fin 13) (g : ℝ → ℝ) :
    (∫ x in (V13.Flow.left (C a i) 0)..(V13.Flow.right (C a i) 0),
      g (V13.Flow.val (C a i) 0 x) * dens classical x) =
    ∫ z in (-1:ℝ)..1, span i a * (g (V i a z) * dens classical (X i a z)) := by
  let F := fun x => g (V13.Flow.val (C a i) 0 x) * dens classical x
  have hn : span i a ≠ 0 := by unfold span; linarith only [ha i]
  have hl : span i a*(-1)+mid i a = Trial.wide a i.castSucc := by unfold span mid; ring
  have hr : span i a*1+mid i a = Trial.wide a i.succ := by unfold span mid; ring
  have he : (∫ z in (-1:ℝ)..1, span i a * F (span i a*z+mid i a)) =
      ∫ x in Trial.wide a i.castSucc..Trial.wide a i.succ, F x := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add F hn,hl,hr,
      smul_eq_mul,mul_inv_cancel_left₀ hn]
  rw [←(blocks a).left,←(blocks a).right]
  refine he.symm.trans (intervalIntegral.integral_congr ?_)
  intro z _
  have he' : 2*(X i a z-Trial.wide a i.castSucc)/(Trial.wide a i.succ-Trial.wide a i.castSucc)-1 = z := by
    have hp : Trial.wide a i.succ-Trial.wide a i.castSucc ≠ 0 := by linarith only [ha i]
    rw [sub_eq_iff_eq_add,div_eq_iff hp]
    unfold X span mid
    ring
  simp only [F,C,fixedState,state,V13.Flow.val,zero_mul,add_zero]
  change span i a * (g (u (Trial.wide a) cells (argument a) i (X i a z)) *
    dens classical (X i a z)) = _
  rw [u,he']
  rfl

def integrateSite (g : ℝ → ℝ) (p : ℝ × ℝ) (i : Fin 13) :=
  ∫ z in (-1:ℝ)..1, span i p.1 * (g (V i p.1 z) *
    V13.Flow.gauss (p.2 - V i p.1 z) * dens classical (X i p.1 z))

theorem site_continuous {g : ℝ → ℝ} (hg : Continuous g) (i : Fin 13) :
    Continuous (fun p => integrateSite g p i) := by
  have hx : Continuous (Function.uncurry (X i)) := by
    have hl := (wide_cont i.castSucc).continuous
    have hr := (wide_cont i.succ).continuous
    have hl' := hl.comp (continuous_fst (X:=ℝ) (Y:=ℝ))
    have hr' := hr.comp (continuous_fst (X:=ℝ) (Y:=ℝ))
    exact (((hr'.sub hl').div_const 2).mul continuous_snd).add ((hr'.add hl').div_const 2)
  have hw : Continuous (span i) :=
    ((wide_cont i.succ).continuous.sub (wide_cont i.castSucc).continuous).div_const _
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
    ∑ i : Fin 13, integrateSite (fun _ => 1) (a,y) i := by
  unfold V13.Flow.total
  apply Finset.sum_congr rfl
  intro i _
  simpa only [V13.Flow.slab,V13.Flow.density,V13.Flow.zed,zero_mul,add_zero,
    integrateSite,one_mul] using decoder_coordinates ha i (fun v => V13.Flow.gauss (y-v))

theorem decode_linear (ha : Allowed a) (y : ℝ) :
    V13.Flow.linear (C a) (dens classical) y 0 0 0 =
    ∑ i : Fin 13, integrateSite id (a,y) i := by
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
  have h₁ : Continuous (fun p => ∑ i : Fin 13, integrateSite id p i) :=
    continuous_finsetSum _ (fun i _ => site_continuous continuous_id i)
  have h₂ : Continuous (fun p => ∑ i : Fin 13, integrateSite (fun _ => 1) p i) :=
    continuous_finsetSum _ (fun i _ => site_continuous continuous_const i)
  apply (h₁.continuousAt.div h₂.continuousAt hn.ne').congr
  filter_upwards [continuous_fst.continuousAt.eventually (inside_open.mem_nhds ha)] with p hp
  simp only [Function.uncurry,receiver,V13.Flow.postAt,V13.Flow.receiver,
    decode_linear hp.1,decode_total hp.1]
  rfl

end Wits.Gaussian.V14.Outer.Wide13.Decoder
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide13.Decoder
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

end Wits.Gaussian.V14.Outer.Wide13.Decoder
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide13.Decoder
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false
variable {a v θ : ℝ}

def kernelWeight (i : Fin 13) (p : ℝ × ℝ) := span i p.1 * dens classical (X i p.1 p.2)
def kernelEffort (i : Fin 13) (p : ℝ × ℝ) :=
  kernelWeight i p * (0.04*(V i p.1 p.2-X i p.1 p.2)^2)
def velocityPart (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ g p ((1:ℝ),(0:ℝ))

theorem kernel_smooth (i : Fin 13) :
    ContDiff ℝ 1 (kernelWeight i) ∧ ContDiff ℝ 1 (kernelEffort i) := by
  have hf : ContDiff ℝ 1 (dens classical) := by
    rw [show dens classical = fun x => (Real.sqrt (2*Real.pi))⁻¹/5 * Real.exp (-(x^2)/50)
      from funext (dens_eq rfl)]
    simp only [div_eq_mul_inv]
    exact contDiff_const.mul (Real.contDiff_exp.comp
      ((contDiff_id.pow 2).neg.mul contDiff_const))
  have hl := (wide_cont i.castSucc).comp
    (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1) from contDiff_fst)
  have hr := (wide_cont i.succ).comp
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

def firstKernel (i : Fin 13) (a : ℝ) (p : ℝ × ℝ) :=
  velocityPart (kernelEffort i) p +
  (velocityPart (kernelWeight i) p * R (receiver a) (V i p.1 p.2) +
    kernelWeight i p * (2 * V13.Flow.rowSlope 0 (receiver a) 0 (V i p.1 p.2) *
      velocityPart (Function.uncurry (V i)) p))

theorem first_kernel_eq (ha : Allowed a) (i : Fin 13) (t z : ℝ) :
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

theorem rate_density_continuous (i : Fin 13) (p : (ℝ × ℝ) × ℝ) (hp : p.1.1 ∈ insidePhase) :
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

def varyingRate (a t : ℝ) := ∑ i : Fin 13, ∫ z in (-1:ℝ)..1, slopeDensity a i t z

theorem rate_continuous (ha : a ∈ insidePhase) (θ : ℝ) :
    ContinuousAt (Function.uncurry varyingRate) (a,θ) := by
  let S := {p : ℝ × ℝ | p.1 ∈ insidePhase}
  have hs : S ∈ 𝓝 (a,θ) := continuous_fst.continuousAt.eventually (inside_open.mem_nhds ha)
  have hc : ContinuousOn (Function.uncurry varyingRate) S := by
    rw [continuousOn_iff_continuous_restrict]
    change Continuous (fun p : S => ∑ i : Fin 13, ∫ z in (-1:ℝ)..1, slopeDensity p.val.1 i p.val.2 z)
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
    HasDerivAt (InnerPaper.Near.TrialGrid.wideCost) (speedPrice a) a := by
  refine Arc.First.envelope (inside_open.mem_nhds ha)
    (F:=price) (D:=varyingRate) (fun _ hs t => rate_at hs.1 t)
    (fun _ hs => actual_cost hs.1) ?_ (rate_continuous ha a)
  intro s hs t ht
  rw [←frozen_cost hs.1 ht.1]
  exact finite_refit (restricted classical (by norm_num : (0:ℝ)<49.4)) (valid_fit hs.1 t) _

theorem wide_regular (ht : |θ-phase| ≤ 0.12) :
    DifferentiableAt ℝ InnerPaper.Near.TrialGrid.wideCost θ :=
  (exact_price_derivative (wide_interior ht)).differentiableAt

end Wits.Gaussian.V14.Outer.Wide13.Decoder
end

open Set Real Filter Topology MeasureTheory
noncomputable section
namespace Wits.Gaussian.V14.Interpolation
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option Elab.async false
set_option autoImplicit false
variable {M r h c x : ℝ} {n : ℕ} {F : ℂ → ℂ}

def realPanel (c h : ℝ) (F : ℂ → ℂ) (x : ℝ) := (F (((x-c)/h:ℝ):ℂ)).re

theorem realPanel_eval (hh : 0<h) (t : ℝ) : realPanel c h F (c+h*cos t) = (F (cos t)).re := by
  rw [realPanel,show (c+h*cos t-c)/h = cos t by rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hh.ne']]

/-- Both interpolation error terms in the manuscript, including the two ends.
No extra derivative assumption on the restricted real part is needed. -/
theorem Ellipse.panel_errors (a : Ellipse M r F) (hn : 0<n) (hh : 0<h)
    (hx : x ∈ Icc (c-h) (c+h)) :
    let f := realPanel c h F
    let p := poly n c h (values f n c h)
    DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ p x ∧
      |f x-p x| ≤ valueTail M r n ∧
      |deriv f x - deriv p x| ≤ diffTail M r n h := by
  let s := arccos ((x-c)/h)
  have hM : 0 ≤ M := by
    have hr : 0 < r := one_pos.trans a.radius
    exact (norm_nonneg _).trans (a.bound (r:ℂ) (by rw [Complex.norm_real,Real.norm_of_nonneg hr.le]))
  have hz : ‖circleMap 0 1 s‖ ∈ Icc (1:ℝ) r := by
    rw [norm_circleMap_zero,abs_one]
    exact ⟨le_rfl,a.radius.le⟩
  have hd := a.regular _ hz
  rw [jouk_angle,show cos s = (x-c)/h from to_phase hh hx] at hd
  have hf : DifferentiableAt ℝ (realPanel c h F) x :=
    (HasDerivAt.comp (h₂:=fun t : ℝ => (F t).re) (h:=fun t : ℝ => (t-c)/h) x
      hd.hasDerivAt.real_of_complex
      (((hasDerivAt_id' x).sub_const c).div_const h)).differentiableAt
  have he : Expansion M r (fun t => realPanel c h F (c+h*cos t)) := by
    simp_rw [realPanel_eval hh]
    exact a.expands
  refine ⟨hf,poly_smooth _ _ _ _ _,?_,true_derivative hn hM a.radius hh he hx hf.hasDerivAt⟩
  rw [poly_error hn hh _ hx]
  exact error_from_modes hn (θ:=s) ⟨arccos_nonneg _,arccos_le_pi _⟩ hM a.radius he

end Wits.Gaussian.V14.Interpolation
end

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Exact
open Parameters Reference V13.FixedPath Link Remote Outer.Debit
open Interpolation
set_option maxRecDepth 45000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

/-- The hypotheses on the measured panels. The second
derivative and the claimed numerical tolerances are now consequences. -/
structure TwelveMeasurements : Prop where
  primary : Interpolation.Original arcCost
  continuation : Interpolation.Extended arcCost

theorem primary_bound (h : TwelveMeasurements) (t : ℝ) (ht : t ∈ Icc (0:ℝ) phase) :
    PhasePrices.Test arcCost t 1.7e-8 := by
  obtain ⟨hd,he⟩ := Interpolation.original_all h.primary t ht
  exact ⟨Outer.Arc.Endpoint.Right.arc_regular ⟨ht.1,ht.2.trans (by linarith)⟩,hd,he.le⟩

theorem continuation_bound (h : TwelveMeasurements) (t : ℝ) (ht : t ∈ Icc phase (phase+0.070)) :
    PhasePrices.Test arcCost t 2.8e-8 := by
  obtain ⟨hd,he⟩ := Interpolation.continued_all h.continuation t
    (by rw [show (0.07:ℝ) = 0.070 by norm_num]; exact ht)
  exact ⟨Outer.Arc.Endpoint.Right.arc_regular ⟨(by norm_num [phase] : (0:ℝ) ≤ phase).trans ht.1,ht.2⟩,hd,he.le⟩

theorem from_local_measurements (hl : Interpolation.LocalThirteen phaseCost) (t : ℝ)
    (ht : |t-phase| ≤ 0.002) :
    DifferentiableAt ℝ phaseCost t ∧ DifferentiableAt ℝ (deriv phaseCost) t ∧
      |deriv (deriv phaseCost) t - 2.1275e-7| < 2e-10 := by
  have hm : |t-pinned| < 0.004 := ht.trans_lt (by norm_num)
  exact ⟨(phase_first_variation hm).differentiableAt,Interpolation.local_all hl t ht⟩

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Exact
end


/-! Static checks in E.18. Analytic majorants are separate from the finite
measurements. Only the evaluation on the ellipse and the retained-tail
allowances are used away from the sample nodes. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Static
open Central Parameters Reference Outer.Debit Moving Moving.Trial Interpolation
set_option maxHeartbeats 22000000
set_option maxRecDepth 45000
set_option autoImplicit false
set_option Elab.async false

variable {m n l : ℕ} {r c h v e θ η ζ t q x z : ℝ}

def panel (c h t : ℝ) := c+h*Real.cos t
def place (a b q z : ℝ) := (a+b+(b-a)*q*Real.cos z)/2

theorem angle (hh : 0<h) (ht : |θ-c| ≤ h) :
    ∃ t ∈ Icc (0:ℝ) Real.pi, θ = panel c h t := by
  have hd : |(θ-c)/h| ≤ 1 := by
    rw [abs_div,abs_of_pos hh,div_le_iff₀ hh,one_mul]
    exact ht
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  refine ⟨Real.arccos ((θ-c)/h),⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩,?_⟩
  rw [panel,Real.cos_arccos hl hu,mul_div_cancel₀ _ hh.ne']
  ring

theorem inside {a b : ℝ} (hw : 6.5 < b-a) (hq : 1.14 ≤ q)
    (hx : x ∈ Icc (a-0.45) (b+0.45)) :
    ∃ z ∈ Icc (0:ℝ) Real.pi, x = place a b q z := by
  have hp : 0 < (b-a)*q := mul_pos (by linarith) (by linarith)
  have H := mul_le_mul_of_nonneg_left hq (show 0 ≤ b-a by linarith)
  let y := (2*x-a-b)/((b-a)*q)
  have hl : -1 ≤ y := (le_div_iff₀ hp).mpr (by linarith only [hx.1,H,hw])
  have hu : y ≤ 1 := (div_le_iff₀ hp).mpr (by linarith only [hx.2,H,hw])
  refine ⟨Real.arccos y,⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩,?_⟩
  rw [place,Real.cos_arccos hl hu,show (b-a)*q*y = 2*x-a-b by exact mul_div_cancel₀ _ hp.ne']
  ring

def SquareTest (n : ℕ) (r c h v e : ℝ) (A : ℝ → ℝ) :=
  ∃ f g : ℝ → ℝ, Expansion 1e15 r f ∧
    (∀ j : ℕ, j ≤ n → ∃ y : ℝ, y^2 ≤ v ∧ |g (node n j)-y| ≤ e) ∧
    (∀ j : ℕ, j ≤ n → f (node n j) = g (node n j)^2) ∧
    ∀ t ∈ Icc (0:ℝ) Real.pi, |A (panel c h t)-f t| ≤ 1e-30

def SquareRule (n : ℕ) (r v e η : ℝ) :=
  ∀ {t w : ℝ} {f g : ℝ → ℝ}, t ∈ Icc (0:ℝ) Real.pi →
    Measurements n r t w f g v e 1e-30 → |w| < η

theorem SquareTest.use {A : ℝ → ℝ} {w : ℝ} (ha : SquareTest n r c h v e A)
    (hn : 0<n) (hr : 1<r) (ht : t ∈ Icc (0:ℝ) Real.pi)
    (he : A (panel c h t) = w^2) (hu : SquareRule n r v e η) : |w| < η := by
  obtain ⟨f,g,hf,hy,hg,hτ⟩ := ha
  apply hu (f:=f) (g:=g) ht
  exact ⟨hy,hg,error_from_modes hn ht (by norm_num) hr hf,by rw [←he];exact hτ _ ht⟩

def StripTest (l : ℕ) (r c h q v : ℝ) (a b : ℝ → ℝ) (S : ℝ → ℝ → ℝ) :=
  ∃ g : ℝ → ℝ → ℝ,
    (∀ z ∈ Icc (0:ℝ) Real.pi, Expansion 1e5 r (fun t => g t z)) ∧
    (∀ j : ℕ, j ≤ l → Expansion 1e5 5.8 (g (node l j))) ∧
    (∀ j : ℕ, j ≤ l → ∀ k : ℕ, k ≤ 24 →
      ∃ y : ℝ, |y| ≤ v ∧ |g (node l j) (node 24 k)-y| ≤ 3e-13) ∧
    ∀ t ∈ Icc (0:ℝ) Real.pi, ∀ z ∈ Icc (0:ℝ) Real.pi,
      |S (panel c h t) (place (a (panel c h t)) (b (panel c h t)) q z)-g t z| ≤ 1e-30

def StripRule (l : ℕ) (r : ℝ) :=
  ∀ {t z w : ℝ} {g : ℝ → ℝ → ℝ}, TensorErrors l r t z w g →
    t ∈ Icc (0:ℝ) Real.pi → z ∈ Icc (0:ℝ) Real.pi → |w| < 5e-11

theorem StripTest.use {a b : ℝ → ℝ} {S : ℝ → ℝ → ℝ}
    (ha : StripTest l r c h q v a b S)
    (hl : 0<l) (hr : 1<r) (hv : v ≤ 2.1e-12) (hq : 1.14 ≤ q)
    (ht : t ∈ Icc (0:ℝ) Real.pi) (hu : StripRule l r)
    (hw : 6.5 < b (panel c h t)-a (panel c h t))
    (hx : x ∈ Icc (a (panel c h t)-0.45) (b (panel c h t)+0.45)) :
    |S (panel c h t) x| < 5e-11 := by
  obtain ⟨g,he,hg,hy,hτ⟩ := ha
  obtain ⟨u,hu',rfl⟩ := inside hw hq hx
  refine hu (g:=g) ⟨?_,?_,?_,hτ _ ht _ hu'⟩ ht hu'
  · intro j hj k hk
    obtain ⟨y,hy',hb⟩ := hy _ hj _ hk
    exact ⟨y,hy'.trans hv,hb⟩
  · exact fun j hj => error_from_modes (by decide) hu' (by norm_num) (by norm_num) (hg _ hj)
  exact error_from_modes hl ht (by norm_num) hr (he _ hu')

variable {L A B : ℝ} {a : ℝ → Fin (m+2) → ℝ} {P : Fin (m+1) → Outer.Polynomial}
    {u : ℝ → ℝ} {p : Fin m} {track : Fin (m+1) → Prop}

def jumpSum (L : ℝ) (a : ℝ → Fin (m+2) → ℝ) (P : Fin (m+1) → Outer.Polynomial)
    (u : ℝ → ℝ) (p : Fin m) (θ : ℝ) :=
  ∑ i : Fin m, if i = p then 0 else
    dens classical (a θ i.succ.castSucc) * staticJump classical L (a θ) P (u θ) i ^ 2

structure Samples (n l : ℕ) (r c h q A B v L : ℝ) (a : ℝ → Fin (m+2) → ℝ)
    (P : Fin (m+1) → Outer.Polynomial) (u : ℝ → ℝ) (p : Fin m) (track : Fin (m+1) → Prop) : Prop where
  gradient : SquareTest n r c h A 3e-13
    (fun s => TrialCost.score classical L (basic (a s) P (u s)) ^ 2)
  jumps : SquareTest n r c h B 1.1e-12 (jumpSum L a P u p)
  strips : ∀ i, track i → StripTest l r c h q v (fun s => a s i.castSucc)
    (fun s => a s i.succ) (fun s => staticSlope classical L (a s) P (u s) i)

theorem Samples.apply (d : Samples n l r c h q A B v L a P u p track)
    (hn : 0<n) (hl : 0<l) (hr : 1<r) (hh : 0<h) (hv : v ≤ 2.1e-12) (hq : 1.14 ≤ q)
    (hθ : |θ-c| ≤ h) (hi : ∀ i, track i → 6.5 < a θ i.succ - a θ i.castSucc)
    (hg : SquareRule n r A 3e-13 η) (hj : SquareRule n r B 1.1e-12 ζ)
    (hs : StripRule l r) : FullRows classical L (a θ) P (u θ) p track η ζ := by
  obtain ⟨s,ht,rfl⟩ := angle hh hθ
  refine ⟨(le_abs_self _).trans_lt (d.gradient.use hn hr ht rfl hg),?_,?_⟩
  · let J := jumpSum L a P u p (panel c h s)
    have hJ : 0 ≤ J := by
      unfold J jumpSum
      refine Finset.sum_nonneg fun i _ => ?_
      split
      · exact le_rfl
      exact mul_nonneg (gaussianPDFReal_pos _ _ _ classical.Vpos).le (sq_nonneg _)
    have he : J = (Real.sqrt J)^2 := (Real.sq_sqrt hJ).symm
    have H := d.jumps.use hn hr ht he hj
    change J < ζ^2
    exact he.trans_lt (by rw [←sq_abs (Real.sqrt J)]; exact pow_lt_pow_left₀ H (abs_nonneg _) (by decide))
  exact fun i hit x hx => (d.strips i hit).use hl hr hv hq ht hs (hi i hit) hx

def firstSamples (j : ℕ) :=
  Samples 110 55 2.4 (center12 j) span12 1.14 1e-26 1e-23 2.1e-12 44 Moving.Trial.short
    Outer.Arc.cells Outer.Arc.argument 5 (fun i => i ≠ 0 ∧ i ≠ 11)

def nextSamples :=
  Samples 110 55 2.4 (pin+0.035) 0.04375 1.14 1e-24 5e-26 2.1e-12 44 Moving.Trial.short
    Outer.Arc.cells Outer.Arc.argument 5 (fun i => i ≠ 0 ∧ i ≠ 11)

def wideSamples (c : ℝ) :=
  Samples 240 120 1.9 c 0.10 1.15 4e-30 2e-31 1.2e-12 49.4 Moving.Trial.wide
    Outer.Wide13.cells Outer.Wide13.argument 6 (fun _ => True)

theorem arc_length (hθ : θ ∈ Icc (0:ℝ) (phase+0.070))
    (i : Fin 12) (hi : i ≠ 0 ∧ i ≠ 11) :
    6.5 < Moving.Trial.short θ i.succ - Moving.Trial.short θ i.castSucc := by
  have h : |Outer.Arc.argument θ| ≤ 1.045 := by
    rw [Outer.Arc.argument,abs_le]
    unfold phase at hθ
    obtain ⟨h₁,h₂⟩ := hθ
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ (by norm_num)]
      linarith only [h₁]
    rw [sub_le_iff_le_add,div_le_iff₀ (by norm_num)]
    linarith only [h₂]
  have hh := ((Bernstein.Tables.real_target h).length i).1
  have he : Bernstein.Tables.target12 i = 650 :=
    if_neg (not_or.mpr hi)
  rw [he] at hh
  exact lt_of_eq_of_lt (by norm_num : (6.5:ℝ) = ((650:ℕ):ℝ)/100) hh

theorem wide_length (ht : |θ-phase| ≤ 0.12) (i : Fin 13) :
    6.5 < Moving.Trial.wide θ i.succ - Moving.Trial.wide θ i.castSucc := by
  have h : |Outer.Wide13.argument θ| ≤ 1.05 := by
    rw [Outer.Wide13.argument,abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.16),div_le_iff₀ (by norm_num)]
    exact ht.trans (by norm_num)
  exact lt_trans (by norm_num : (6.5:ℝ)<((658:ℕ):ℝ)/100) ((Bernstein.Tables.real_wide h).length i).1

structure Tables : Prop where
  first : ∀ j : ℕ, j < 28 → firstSamples j
  next : nextSamples
  wide : ∀ c ∈ ({pin-0.06,pin+0.06} : Set ℝ), wideSamples c

theorem Tables.first_full (d : Tables) (θ : ℝ) (ht : θ ∈ Icc (0:ℝ) phase) :
    full12 θ 1e-12 1e-11 := by
  obtain ⟨i,hi,hw⟩ := cover_original ht
  have hp : 0<span12 := by norm_num [span12,pin]
  have he : |θ-center12 i| ≤ span12 := by linarith only [hw,hp]
  have h := d.first i hi
  unfold firstSamples at h
  exact h.apply (by decide) (by decide) (by norm_num) hp (by norm_num) (by norm_num)
    he (arc_length ⟨ht.1,ht.2.trans (by linarith)⟩) first_eta first_zeta strip_twelve

theorem Tables.next_full (d : Tables) (θ : ℝ) (ht : θ ∈ Icc phase (phase+0.070)) :
    full12 θ 3e-12 3e-12 := by
  have he : |θ-(pin+0.035)| ≤ 0.04375 := by
    change θ ∈ Icc pin (pin+0.070) at ht
    rw [abs_le]
    constructor <;> linarith only [ht.1,ht.2]
  have h := d.next
  unfold nextSamples at h
  exact h.apply (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    he (arc_length ⟨(by norm_num [phase] : (0:ℝ) ≤ phase).trans ht.1,ht.2⟩)
    continued_eta continued_zeta strip_twelve

theorem Tables.wide_full (d : Tables) (θ : ℝ) (ht : |θ-phase| ≤ 0.12) :
    full13 θ := by
  obtain ⟨c,hc,he⟩ : ∃ c ∈ ({pin-0.06,pin+0.06} : Set ℝ), |θ-c| ≤ 0.10 := by
    change |θ-pin| ≤ 0.12 at ht
    rw [abs_le] at ht
    rcases le_or_gt θ pin with h|h
    · exact ⟨pin-0.06,by simp,abs_le.mpr ⟨by linarith only [ht.1],by linarith only [h]⟩⟩
    exact ⟨pin+0.06,by simp,abs_le.mpr ⟨by linarith only [h],by linarith only [ht.2]⟩⟩
  have h := d.wide c hc
  unfold wideSamples at h
  exact h.apply (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    he (fun i _ => wide_length ht i) wide_eta wide_zeta strip_wide

end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid.Static
end

