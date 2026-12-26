/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACForce

@[expose] public section

-- V14NewActionsSharper 4b64b85016d11e561f4246d1d3b3835f64467df17e8427cf005813709cca6faa
section

/-! In the complex force bound, keep the force and cost weights
separate, and restore the source density on the eight exterior
cells. This gives a smaller Cauchy coefficient bound without
changing the analytic disk or the interpolation radius. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.Sharper
open Parameters V11 Flow
set_option maxRecDepth 45000
set_option maxHeartbeats 16000000
set_option Elab.async false
set_option autoImplicit false
variable {θ x y r : ℝ} {τ U Z : ℂ} {i : Fin 13}

def major (q : Bool) (u y : ℝ) :=
  gauss (y-u)*(if q then 2800 else 10500) +
  gauss (y-u)*(y-u)^2*(if q then 2700 else 0)

theorem weight (q : Bool) (u : ℝ) :
    Integrable (major q u) ∧
    (∫ y, major q u y) = if q then 5500 else 10500 := by
  have hp : Integrable (fun y => gauss (y-u)) := by
    simp_rw [gauss_eq]
    exact integrable_gaussianPDFReal _ _
  have hm : Integrable (fun y => gauss (y-u)*(y-u)^2) :=
    shift_integrable u (Growth.id.sub (Growth.con u)).sq
  have h₁ : (∫ y, gauss (y-u)) = 1 := by
    simp_rw [gauss_eq]
    exact integral_gaussianPDFReal_eq_one _ one_ne_zero
  have h₂ : (∫ y, gauss (y-u)*(y-u)^2) = 1 := by
    rw [integral_sub_right_eq_self (fun y => gauss y*y^2) u]
    have he := unit_second.2
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at he
    simp only [smul_eq_mul,←gauss_eq,sub_zero] at he
    exact he
  refine ⟨(hp.mul_const _).add (hm.mul_const _),?_⟩
  unfold major
  rw [integral_add (hp.mul_const _) (hm.mul_const _),integral_mul_const,
    integral_mul_const,h₁,h₂]
  cases q <;> norm_num

theorem pointwise (q : Bool) (hu : ‖U‖ ≤ 45) (hi : |U.im| ≤ 0.00556)
    (hh : ‖Z‖ ≤ 57) (y : ℝ) : ‖cRowPoint q U Z y‖ ≤ major q U.re y := by
  have he : ‖U-Z‖ ≤ 102 := (norm_sub_le _ _).trans ((add_le_add hu hh).trans (by norm_num))
  have ht := (displacement_complex (z:=U) y).trans (add_le_add (le_refl _) hi)
  have h₁ : 2*|y-U.re| ≤ 1+(y-U.re)^2 := by
    nlinarith only [sq_nonneg (|y-U.re|-1),sq_abs (y-U.re)]
  have hb : ‖integrandFactor q (U-Z) (y-U)‖*1.005 ≤
      (if q then 2800 else 10500)+(y-U.re)^2*(if q then 2700 else 0) := by
    cases q
    · simp only [integrandFactor,Bool.false_eq_true,if_false,norm_pow]
      linarith only [pow_le_pow_left₀ (norm_nonneg _) he 2]
    have h : ‖integrandFactor true (U-Z) (y-U)‖ ≤ 102*(1+102*(|y-U.re|+0.00556)/2) := by
      rw [integrandFactor,if_pos rfl,norm_mul]
      refine le_trans (mul_le_mul he (norm_add_le _ _) (norm_nonneg _) (by norm_num)) ?_
      rw [norm_one,norm_div,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
      exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
        (div_le_div_of_nonneg_right (mul_le_mul he ht (norm_nonneg _) (by norm_num))
          (by norm_num))) (by norm_num)
    simp only [if_true]
    linarith only [h,h₁,sq_nonneg (y-U.re)]
  have hp : 0 < gauss (y-U.re) := bell_positive _
  have hc : ‖complexPhi (y-U)‖ ≤ gauss (y-U.re)*1.005 := by
    rw [exact_envelope,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
      zero_sub,neg_sq]
    exact mul_le_mul_of_nonneg_left (gaussian_scale (hi.trans (by norm_num))) hp.le
  rw [cRowPoint,norm_mul]
  refine (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans ?_
  unfold major
  linarith only [mul_le_mul_of_nonneg_left hb hp.le]

theorem integral (ht : phaseOk τ) (hx : |x| ≤ 1) (q : Bool) (i : Fin 13) :
    ‖∫ y in (-60:ℝ)..60, cPart false q i τ x y‖ ≤ if q then 5500 else 10500 := by
  let u := signalDisk i τ x
  have ⟨_,_,hu,hi,_⟩ := phase_node_bounds ht hx i
  obtain ⟨hm,he⟩ := weight q u.re
  rw [intervalIntegral.integral_of_le (by norm_num : (-60:ℝ) ≤ 60)]
  refine (norm_integral_le_of_norm_le hm.integrableOn ?_).trans
    ((setIntegral_le_integral hm ?_).trans_eq he)
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with y hy
    exact pointwise q hu hi
      (phase_mean_bound ht (abs_le.mpr ⟨hy.1.le,hy.2⟩) false).2.2.le y
  exact .of_forall fun y => by
    have := bell_positive (y-u.re)
    cases q <;> simp only [major,Bool.false_eq_true,if_false,if_true] <;> positivity

theorem row (ht : phaseOk τ) (hx : |x| ≤ 1) (q : Bool) (i : Fin 13) :
    ‖cRow false q i τ x‖ ≤ if q then 5600 else 11000 := by
  obtain ⟨hn,_,hs,_⟩ := phase_node_bounds ht hx i
  let w := signalDisk i τ x-diskNode i τ x
  have hw : ‖w‖ ≤ 95 := (norm_sub_le _ _).trans ((add_le_add hs hn).trans (by norm_num))
  have hm : ‖if q then w else w^2‖ ≤ if q then 95 else (95:ℝ)^2 := by
    split
    · exact hw
    rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) hw _
  unfold cRow
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,show ‖(0.04:ℂ)‖ = (0.04:ℝ) by norm_num]
  exact (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num))
    (integral ht hx q i)).trans (by cases q <;> norm_num)

theorem velocity (ht : phaseOk τ) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖ell i τ x‖ ≤ 1.6 := by
  have hz : ‖(x:ℂ)‖ ≤ 3.5 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hx]
  have hv := (analytic_velocity ht hx i).1
  have hs := (analytic_cell ht hz i).2.2.1
  have hn : ‖nodeRate i τ x‖ < 1.34 :=
    node_real_bound (fun j => (switch_control ht j).1) hx i
  have hl := (length_disk_bound ht i).1
  rw [ell]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_mul,norm_mul,show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  have h₀ : ‖nodeRate i τ x‖*‖slopeDisk i τ x‖*2/‖diskLength i τ‖ ≤ 0.21 := by
    rw [div_le_iff₀ (by linarith only [hl] : 0 < ‖diskLength i τ‖)]
    linarith only [hl,mul_le_mul hn.le hs.le (norm_nonneg _) (by norm_num)]
  linarith only [h₀,hv]

def outside (i : Fin 13) : Prop := i.val < 4 ∨ 9 ≤ i.val
instance (i : Fin 13) : Decidable (outside i) := by unfold outside;infer_instance

theorem boundaries : ∀ i : Fin 13, outside i →
    cutZ i.succ ≤ -16*(arcScale:ℤ) ∨ 16*(arcScale:ℤ) ≤ cutZ i.castSucc := by decide +kernel

theorem remote (ht : phaseOk τ) (hx : |x| ≤ 1) (ho : outside i) :
    15 ≤ |(diskNode i τ x).re| := by
  have hn := (phase_changes ht hx i).1
  rw [diskNode_real] at hn
  have hv := (Complex.abs_re_le_norm _).trans hn
  rw [Complex.sub_re,Complex.ofReal_re] at hv
  obtain ⟨hl,hu⟩ := phase_point phase_origin i hx
  unfold phaseOk at ht
  rcases boundaries i ho with h|h
  · have he : cutRef i.succ ≤ -16 := by
      rw [cutRef,div_le_iff₀ arith_scale]
      exact_mod_cast h
    rw [switch_zero] at hu
    exact le_trans (by linarith only [he,hu,ht,(abs_le.mp hv).2]) (neg_le_abs _)
  have he : 16 ≤ cutRef i.castSucc := by
    rw [cutRef,le_div_iff₀ arith_scale]
    exact_mod_cast h
  rw [switch_zero] at hl
  exact le_trans (by linarith only [he,hl,ht,(abs_le.mp hv).1]) (le_abs_self _)

theorem density (hi : |Z.im| ≤ 0.00536) (hr : 15 ≤ |Z.re|) : ‖cPdf Z‖ ≤ 0.002 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hi 2
  have h' := pow_le_pow_left₀ (by norm_num) hr 2
  rw [sq_abs] at h h'
  have he : (-(Z^2/50)).re ≤ -4 := by
    rw [Complex.neg_re,show (50:ℂ)=((50:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
      pow_two,Complex.mul_re]
    linarith only [h,h']
  have hm : Real.exp (-4) ≤ 0.02 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have ha := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
    rw [←Real.exp_nat_mul] at ha
    norm_num at ha
    linarith only [ha]
  rw [cPdf,norm_mul,norm_div,Complex.norm_of_nonneg norm_pos.le,Complex.norm_ofNat,Complex.norm_exp]
  exact (mul_le_mul (div_le_div_of_nonneg_right density_limit (by norm_num))
    ((Real.exp_le_exp.mpr he).trans hm) (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem source (ht : phaseOk τ) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖phaseSource i τ x‖ ≤ if outside i then 0.01 else 0.37 := by
  split
  · rename_i ho
    change ‖diskLength i τ/2*cPdf (diskNode i τ x)‖ ≤ _
    rw [norm_mul,norm_div,Complex.norm_ofNat]
    exact (mul_le_mul (div_le_div_of_nonneg_right (length_disk_bound ht i).2 (by norm_num))
      (density (phase_node_bounds ht hx i).2.1 (remote ht hx ho))
      (norm_nonneg _) (by norm_num)).trans (by norm_num)
  exact phase_source_bound ht hx i

def bodyCap (i : Fin 13) : ℕ := if outside i then 360 else 13300
theorem budget : (∑ i, bodyCap i) = 69380 := by decide +kernel

theorem body (ht : phaseOk τ) (i : Fin 13) : ‖cBody i τ‖ ≤ bodyCap i := by
  have hm (x : ℝ) (hx : |x| ≤ 1) : ‖cBodyRow i τ x‖ ≤ (bodyCap i:ℝ)/2 := by
    rw [cBodyRow,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
    exact (mul_le_mul (source ht hx i)
      (mul_le_mul (mul_le_mul_of_nonneg_left (row ht hx true i) (by norm_num))
        (velocity ht hx i) (norm_nonneg _) (by norm_num))
      (by positivity) (by split <;> norm_num)).trans (by unfold bodyCap;split <;> norm_num)
  unfold cBody
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=(bodyCap i:ℝ)/2) ?_).trans ?_
  · intro x hx
    rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
    exact hm x (abs_le.mpr ⟨hx.1.le,hx.2⟩)
  norm_num

theorem seam (ht : phaseOk τ) (k : Fin 12) : ‖cSeam k τ‖ ≤ 2400 := by
  have h := (phase_node_bounds ht (by norm_num : |(1:ℝ)|≤1) k.castSucc).2.1
  rw [Complex.ofReal_one] at h
  have hj : ‖cJump false k τ‖ ≤ 22000 := by
    rw [cJump]
    exact (norm_sub_le _ _).trans ((add_le_add
      (row ht (by norm_num : |(1:ℝ)| ≤ 1) false k.castSucc)
      (row ht (by norm_num : |(-1:ℝ)| ≤ 1) false k.succ)).trans (by norm_num))
  rw [cSeam,norm_mul,norm_mul]
  exact (mul_le_mul (cPdf_bound h)
    (mul_le_mul (switch_control ht _).1.le hj (norm_nonneg _) (by norm_num))
    (by positivity) (by norm_num)).trans (by norm_num)

theorem force (ht : phaseOk τ) : ‖cForce τ‖ ≤ 100000 := by
  rw [cForce]
  have hb := (norm_sum_le Finset.univ (fun i => cBody i τ)).trans
    (Finset.sum_le_sum fun i _ => body ht i)
  have hs := (norm_sum_le Finset.univ (fun k => cSeam k τ)).trans
    (Finset.sum_le_sum fun k _ => seam ht k)
  rw [←Nat.cast_sum,budget] at hb
  refine (norm_add_le _ _).trans ((add_le_add hb hs).trans ?_)
  norm_num

end Wits.Gaussian.V13.FixedPath.Sharper
end

end

-- V14NewActionsMoment 298e95c893b22dbc5512b1a7861ffa1583c75cec96676663d1074153ff1d2318
section

/-! After summing source cells at a fixed observation, the quadratic
term in the posterior deviation can be paid for by a Gaussian second
moment. The complex denominator bound is uniform on the strip. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.Sharper.Moment
open Parameters V11 Flow
set_option maxRecDepth 45000
set_option maxHeartbeats 20000000
set_option Elab.async false
set_option autoImplicit false
variable {τ U H : ℂ} {x y t r : ℝ} {i : Fin 13}

def wall (y : ℝ) := max (-60) (min y 60)
def gap (τ : ℂ) (y : ℝ) := ‖phaseReceiver false τ (wall y)-y‖
def distance (i : Fin 13) (τ : ℂ) (y x : ℝ) := ‖signalDisk i τ x-y‖
def M (τ : ℂ) (i : Fin 13) (x y : ℝ) := ‖phaseKernel i τ y x‖ *
  (1+21*((distance i τ y x)^2+(gap τ y)^2))+0.001
def N (τ : ℂ) (i : Fin 13) (x y : ℝ) := ‖phaseKernel i τ y x‖ *
  (1+54*(distance i τ y x)^2)+0.001
def S (i : Fin 13) (τ : ℂ) (y x : ℝ) := phaseKernel i τ y x*(signalDisk i τ x-y)

theorem wall_ok (y : ℝ) : |wall y| ≤ 60 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem gap_eq (τ : ℂ) (hy : |y| ≤ 60) : gap τ y = ‖phaseReceiver false τ y-y‖ := by
  rw [gap,wall,min_eq_left (abs_le.mp hy).2,max_eq_right (abs_le.mp hy).1]

theorem gap_cont (ht : phaseOk τ) : Continuous (gap τ) := by
  have hw : Continuous wall := by unfold wall;fun_prop
  have hv : Continuous (fun y => (τ,wall y)) := continuous_const.prodMk hw
  exact ((((phase_num_cont false).comp hv).div ((phase_den_cont false).comp hv)
    (fun y => (phase_mean_bound ht (wall_ok y) false).1)).sub Complex.continuous_ofReal).norm

theorem cm (ht : phaseOk τ) (i : Fin 13) : Continuous (Function.uncurry (M τ i)) := by
  have hk : Continuous (fun p : ℝ × ℝ => phaseKernel i τ p.2 p.1) :=
    joint_kernel continuous_const continuous_snd continuous_fst i
  have hd : Continuous (fun p : ℝ × ℝ => distance i τ p.2 p.1) :=
    (((phase_signal_cont i τ).comp continuous_fst).sub (Complex.continuous_ofReal.comp continuous_snd)).norm
  have hh : Continuous (fun p : ℝ × ℝ => gap τ p.2) := (gap_cont ht).comp continuous_snd
  unfold Function.uncurry M
  fun_prop

theorem cn (τ : ℂ) (i : Fin 13) : Continuous (Function.uncurry (N τ i)) := by
  have hk : Continuous (fun p : ℝ × ℝ => phaseKernel i τ p.2 p.1) :=
    joint_kernel continuous_const continuous_snd continuous_fst i
  have hd : Continuous (fun p : ℝ × ℝ => distance i τ p.2 p.1) :=
    (((phase_signal_cont i τ).comp continuous_fst).sub (Complex.continuous_ofReal.comp continuous_snd)).norm
  unfold Function.uncurry N
  fun_prop

theorem cs (i : Fin 13) (τ : ℂ) (y : ℝ) : Continuous (S i τ y) :=
  (phase_kernel_cont i τ y).mul ((phase_signal_cont i τ).sub continuous_const)

def packet (i : Fin 13) (τ : ℂ) (y : ℝ) := ∫ x in Ioc (-1:ℝ) 1, S i τ y x

theorem sum_packet (τ : ℂ) (y : ℝ) :
    (∑ i, packet i τ y) = phaseNum false τ y - phaseDen false τ y*y := by
  simp only [phaseNum,phaseDen,phaseBlend,Bool.false_eq_true,if_false,Finset.sum_mul,
    ←Finset.sum_sub_distrib,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  apply Finset.sum_congr rfl
  intro j _
  have ha : IntegrableOn (phaseKernel j τ y) (Icc (-1:ℝ) 1) :=
    (phase_kernel_cont j τ y).continuousOn.integrableOn_compact isCompact_Icc
  have hb : IntegrableOn (fun x => phaseKernel j τ y x * signalDisk j τ x) (Icc (-1:ℝ) 1) :=
    ((phase_kernel_cont j τ y).mul (phase_signal_cont j τ)).continuousOn.integrableOn_compact isCompact_Icc
  simp only [packet,S,mul_sub]
  rw [integral_sub (hb.mono_set Ioc_subset_Icc_self)
    ((ha.mono_set Ioc_subset_Icc_self).mul_const _),integral_mul_const]

theorem projected (ht : phaseOk τ) (hy : |y| ≤ 60) :
    0.8205 * (∑ i, ∫ x in Ioc (-1:ℝ) 1, ‖phaseKernel i τ y x‖) * gap τ y ≤
    ∑ i, ‖packet i τ y‖ := by
  obtain ⟨he,hm,_⟩ := phase_mean_bound ht hy false
  simp only [phaseMass,Bool.false_eq_true,if_false,intervalIntegral.integral_of_le
    (by norm_num : (-1:ℝ) ≤ 1)] at hm
  refine le_trans (mul_le_mul_of_nonneg_right hm (show 0 ≤ gap τ y by unfold gap; positivity))
    (le_trans ?_ (norm_sum_le _ _))
  rw [sum_packet,gap_eq τ hy,←norm_mul]
  exact le_of_eq (congrArg _ (show phaseDen false τ y * (phaseReceiver false τ y-y) =
    phaseNum false τ y - phaseDen false τ y*y by rw [phaseReceiver,mul_sub,mul_div_cancel₀ _ he]))

theorem section_x {F : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry F))
    (y : ℝ) : Continuous (fun x => F x y) :=
  hc.comp (continuous_id.prodMk continuous_const)

theorem section_y {F : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry F))
    (x : ℝ) : Continuous (F x) :=
  hc.comp (continuous_const.prodMk continuous_id)

theorem ic {F : ℝ → ℝ} (hc : Continuous F) {a b : ℝ} : IntegrableOn F (Ioc a b) :=
  (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem cell (ht : phaseOk τ) (i : Fin 13) (y : ℝ) :
    (∫ x in Ioc (-1:ℝ) 1, M τ i x y) + 66 * gap τ y * ‖packet i τ y‖ ≤
    (∫ x in Ioc (-1:ℝ) 1, N τ i x y) + 54 * (gap τ y)^2 *
      ∫ x in Ioc (-1:ℝ) 1, ‖phaseKernel i τ y x‖ := by
  have ha := ic (a:=(-1:ℝ)) (b:=1) (section_x (cm ht i) y)
  have hb := ic (a:=(-1:ℝ)) (b:=1) (section_x (cn τ i) y)
  have hc := ic (a:=(-1:ℝ)) (b:=1) (phase_kernel_cont i τ y).norm
  have hd := ic (a:=(-1:ℝ)) (b:=1) (cs i τ y).norm
  have hr : 0 ≤ gap τ y := by unfold gap; positivity
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (norm_integral_le_integral_norm (μ:=volume.restrict (Ioc (-1:ℝ) 1)) (S i τ y)) (by positivity))).trans ?_
  rw [←integral_const_mul,←integral_const_mul,←integral_add ha (hd.const_mul _),
    ←integral_add hb (hc.const_mul _)]
  refine integral_mono (ha.add (hd.const_mul _)) (hb.add (hc.const_mul _)) ?_
  intro x
  simp only [Pi.add_apply,M,N,S,norm_mul,distance]
  linarith only [mul_nonneg (norm_nonneg (phaseKernel i τ y x))
    (sq_nonneg (gap τ y-‖signalDisk i τ x-y‖))]

theorem fixed (ht : phaseOk τ) (hy : |y| ≤ 60) :
    (∑ i, ∫ x in Ioc (-1:ℝ) 1, M τ i x y) ≤ ∑ i, ∫ x in Ioc (-1:ℝ) 1, N τ i x y := by
  have ha := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => cell ht i y)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at ha
  have hr : 0 ≤ gap τ y := by unfold gap; positivity
  have hb := mul_le_mul_of_nonneg_left (projected ht hy) hr
  have hc : 0 ≤ ∑ i, ∫ x in Ioc (-1:ℝ) 1, ‖phaseKernel i τ y x‖ :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
  linarith only [ha,hb,mul_nonneg hc (sq_nonneg (gap τ y))]

theorem swap {F : Fin 13 → ℝ → ℝ → ℝ}
    (hc : ∀ i, Continuous (Function.uncurry (F i))) :
    (∑ i, ∫ x in Ioc (-1:ℝ) 1, ∫ y in Ioc (-60:ℝ) 60, F i x y) =
    ∫ y in Ioc (-60:ℝ) 60, ∑ i, ∫ x in Ioc (-1:ℝ) 1, F i x y := by
  have h (i : Fin 13) : Integrable (Function.uncurry (F i))
      ((volume.restrict (Ioc (-1:ℝ) 1)).prod (volume.restrict (Ioc (-60:ℝ) 60))) := by
    rw [Measure.prod_restrict]
    exact ((hc i).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hm (i : Fin 13) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun y => ∫ x in Ioc (-1:ℝ) 1, F i x y) (Ioc (-60:ℝ) 60) :=
    (h i).integral_prod_right
  rw [integral_finsetSum _ hm]
  exact Finset.sum_congr rfl fun i _ => integral_integral_swap (f:=F i) (h i)

theorem integrability {F : Fin 13 → ℝ → ℝ → ℝ}
    (hc : ∀ i, Continuous (Function.uncurry (F i))) :
    IntegrableOn (fun y => ∑ i, ∫ x in Ioc (-1:ℝ) 1, F i x y) (Ioc (-60:ℝ) 60) := by
  apply integrable_finsetSum
  intro i _
  have h : Integrable (Function.uncurry (F i))
      ((volume.restrict (Ioc (-1:ℝ) 1)).prod (volume.restrict (Ioc (-60:ℝ) 60))) := by
    rw [Measure.prod_restrict]
    exact ((hc i).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact h.integral_prod_right

theorem summed (ht : phaseOk τ) :
    (∑ i, ∫ x in Ioc (-1:ℝ) 1, ∫ y in Ioc (-60:ℝ) 60, M τ i x y) ≤
    ∑ i, ∫ x in Ioc (-1:ℝ) 1, ∫ y in Ioc (-60:ℝ) 60, N τ i x y := by
  rw [swap (cm ht),swap (cn τ)]
  exact setIntegral_mono_on (integrability (cm ht)) (integrability (cn τ)) measurableSet_Ioc
    (fun y hy => fixed ht (abs_le.mpr ⟨hy.1.le,hy.2⟩))

end Wits.Gaussian.V13.FixedPath.Sharper.Moment
end


/-! Split the complex force integrand into the source maximum and a
posterior term controlled by the summed second moment. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.Sharper.Moment
open Parameters V11 Flow
set_option maxRecDepth 45000
set_option maxHeartbeats 20000000
set_option Elab.async false
set_option autoImplicit false
variable {τ U H : ℂ} {x y t r : ℝ} {i : Fin 13}

theorem inner_factor (hx : ‖U-y‖ ≤ 20) :
    ‖integrandFactor true (U-H) (y-U)‖ ≤ 1+21*(‖U-y‖^2+‖H-y‖^2) := by
  have hd : ‖U-H‖ ≤ ‖U-y‖+‖H-y‖ := by
    rw [←sub_add_sub_cancel U (y:ℂ) H]
    exact (norm_add_le _ _).trans_eq (by rw [norm_sub_rev H])
  have hg : ‖U-H‖^2 ≤ 2*(‖U-y‖^2+‖H-y‖^2) := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hd 2,sq_nonneg (‖U-y‖-‖H-y‖)]
  rw [integrandFactor,if_pos rfl,norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_one,norm_div,norm_mul,Complex.norm_ofNat,norm_sub_rev (y:ℂ)]
  linarith only [hg,sq_nonneg (‖U-H‖-1),mul_le_mul_of_nonneg_left hx (sq_nonneg ‖U-H‖)]

theorem tiny (hu : ‖U‖ ≤ 45) (hi : |U.im| ≤ 0.00556) (hh : ‖H‖ ≤ 57)
    (hy : |y| ≤ 60) (hx : 20 < ‖U-y‖) : ‖cRowPoint true U H y‖ ≤ 0.001 := by
  have hv := (displacement_complex (z:=U) y).trans (add_le_add (le_refl _) hi)
  rw [norm_sub_rev] at hv
  have hf : 19 ≤ |y-U.re| := by linarith only [hv,hx]
  have hl := pow_le_pow_left₀ (by norm_num) hf 2
  rw [sq_abs] at hl
  have hr : |y-U.re| ≤ 105 :=
    (abs_sub _ _).trans (by linarith only [hy,hu,Complex.abs_re_le_norm U])
  have hr' := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hr'
  have hx' : gauss (y-U.re) ≤ 1e-14 := by
    have he : -((y-U.re)^2/2) ≤ -40 := by linarith only [hl]
    have hm : Real.exp (-40) ≤ 1e-14 := by
      rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have ha := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 40
      rw [←Real.exp_nat_mul] at ha
      norm_num at ha
      linarith only [ha]
    unfold gauss
    exact (mul_le_mul density_limit ((Real.exp_le_exp.mpr he).trans hm)
      (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  refine (pointwise true hu hi hh y).trans ?_
  simp only [major,if_true]
  linarith only [hx',mul_le_mul hx' hr' (sq_nonneg _) (by norm_num)]

theorem paid (ht : phaseOk τ) (hx : |x| ≤ 1) (hy : |y| ≤ 60) (i : Fin 13) :
    ‖phaseSource i τ x‖ * ‖cPart false true i τ x y‖ ≤ M τ i x y := by
  let u := signalDisk i τ x
  let h := phaseReceiver false τ y
  have h₁ : ‖u‖ ≤ 45 := (phase_node_bounds ht hx i).2.2.1
  have h₂ : |u.im| ≤ 0.00556 := (phase_node_bounds ht hx i).2.2.2.1
  have h₃ : ‖h‖ ≤ 57 := (phase_mean_bound ht hy false).2.2.le
  rw [M,distance,gap_eq τ hy]
  rcases le_or_gt ‖u-y‖ 20 with h₀|h₀
  · rw [phaseKernel,norm_mul,cPart,cRowPoint,norm_mul]
    refine le_trans ?_ (le_add_of_nonneg_right (by norm_num))
    rw [mul_comm (‖integrandFactor _ _ _‖) (‖complexPhi _‖),←mul_assoc]
    exact mul_le_mul_of_nonneg_left (inner_factor h₀) (by positivity)
  exact (mul_le_mul (phase_source_bound ht hx i) (tiny h₁ h₂ h₃ hy h₀) (norm_nonneg _) (by norm_num)).trans
    (le_trans (by norm_num) (le_add_of_nonneg_left (by positivity)))

def raw (u y : ℝ) := gauss (y-u)*2 + gauss (y-u)*(y-u)^2*55

theorem raw_int (u : ℝ) :
    Integrable (raw u) ∧ (∫ y, raw u y) = 57 := by
  have hp : Integrable (fun y => gauss (y-u)) := by
    simp_rw [gauss_eq]
    exact integrable_gaussianPDFReal _ _
  have hm : Integrable (fun y => gauss (y-u)*(y-u)^2) :=
    shift_integrable u (Growth.id.sub (Growth.con u)).sq
  have h₁ : (∫ y, gauss (y-u)) = 1 := by
    simp_rw [gauss_eq]
    exact integral_gaussianPDFReal_eq_one _ one_ne_zero
  have h₂ : (∫ y, gauss (y-u)*(y-u)^2) = 1 := by
    rw [integral_sub_right_eq_self (fun y => gauss y*y^2) u]
    have he := unit_second.2
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at he
    simp only [smul_eq_mul,←gauss_eq,sub_zero] at he
    exact he
  refine ⟨(hp.mul_const _).add (hm.mul_const _),?_⟩
  unfold raw
  rw [integral_add (hp.mul_const _) (hm.mul_const _),integral_mul_const,
    integral_mul_const,h₁,h₂]
  norm_num

theorem raw_bound (hi : |U.im| ≤ 0.00556) (y : ℝ) :
    ‖complexPhi (y-U)‖ * (1+54*‖U-y‖^2) ≤ raw U.re y := by
  have hp : 0 < gauss (y-U.re) := bell_positive _
  have hc : ‖complexPhi (y-U)‖ ≤ gauss (y-U.re)*1.005 := by
    rw [exact_envelope,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
      zero_sub,neg_sq]
    exact mul_le_mul_of_nonneg_left (gaussian_scale (hi.trans (by norm_num))) hp.le
  have he : 1.005*(1+54*‖U-y‖^2) ≤ 2+(y-U.re)^2*55 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at hh
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
      Complex.ofReal_im,sub_zero]
    linarith only [hh,sq_nonneg (y-U.re)]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  unfold raw
  linarith only [mul_le_mul_of_nonneg_left he hp.le]

theorem n_row (ht : phaseOk τ) (hx : |x| ≤ 1) (i : Fin 13) :
    (∫ y in Ioc (-60:ℝ) 60, N τ i x y) ≤ ‖phaseSource i τ x‖*57 + 0.12 := by
  let U := signalDisk i τ x
  let B := ‖phaseSource i τ x‖
  obtain ⟨hi,he⟩ := raw_int U.re
  have h₀ := ic (a:=(-60:ℝ)) (b:=60) (section_y (cn τ i) x)
  have h₁ := (hi.const_mul B).integrableOn (s:=Ioc (-60:ℝ) 60)
  have h₂ : (∫ y in Ioc (-60:ℝ) 60, N τ i x y) ≤
      ∫ y in Ioc (-60:ℝ) 60, B*raw U.re y +0.001 := by
    apply setIntegral_mono_on h₀ (h₁.add (integrable_const _)) measurableSet_Ioc
    intro y _
    change N τ i x y ≤ B*raw U.re y+0.001
    rw [N,distance,phaseKernel,norm_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (raw_bound (phase_node_bounds ht hx i).2.2.2.1 y) (norm_nonneg _)) le_rfl
  rw [integral_add h₁ (integrable_const _),integral_const_mul,setIntegral_const,
    smul_eq_mul,Real.volume_real_Ioc] at h₂
  have hb := setIntegral_le_integral (s:=Ioc (-60:ℝ) 60) hi (.of_forall fun y => by
    have := bell_positive (y-U.re)
    unfold raw; positivity)
  rw [he] at hb
  refine h₂.trans (add_le_add (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) ?_)
  norm_num

def charge (i : Fin 13) : ℕ := if outside i then 1 else 37

theorem charges : (∑ i, charge i) = 193 := by decide +kernel

theorem cell_rate (ht : phaseOk τ) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖phaseSource i τ x‖ ≤ (charge i:ℝ)/100 := by
  refine (source ht hx i).trans ?_
  unfold charge
  split <;> norm_num

def term (F : ℝ → ℝ → ℝ) (x : ℝ) := ∫ y in Ioc (-60:ℝ) 60, F x y

theorem term_int {F : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry F)) :
    IntegrableOn (term F) (Ioc (-1:ℝ) 1) := by
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (-1:ℝ) 1)).prod (volume.restrict (Ioc (-60:ℝ) 60))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact hi.integral_prod_left

theorem force_row (ht : phaseOk τ) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖cBodyRow i τ x‖ ≤ 3.2*((charge i:ℝ)/100*4 + term (M τ i) x) := by
  have hd := velocity ht hx i
  have hp := phase_node_bounds ht hx i
  have hc : ‖signalDisk i τ x - diskNode i τ x‖ ≤ 95 :=
    (norm_sub_le _ _).trans ((add_le_add hp.2.2.1 hp.1).trans (by norm_num))
  have hw : ‖phaseSource i τ x * ∫ y in (-60:ℝ)..60, cPart false true i τ x y‖ ≤
      term (M τ i) x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-60:ℝ)≤60),←integral_const_mul]
    refine norm_integral_le_of_norm_le (ic (section_y (cm ht i) x)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [norm_mul]
    exact paid ht hx (abs_le.mpr ⟨hy.1.le,hy.2⟩) i
  have he : ‖phaseSource i τ x*cRow false true i τ x‖ ≤
      (charge i:ℝ)/100*4 + term (M τ i) x := by
    simp only [cRow,if_true,mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ hw)
    rw [norm_mul,norm_mul,show ‖(0.04:ℂ)‖ = (0.04:ℝ) by norm_num]
    exact mul_le_mul (cell_rate ht hx i) (by linarith only [hc]) (by positivity) (by positivity)
  rw [cBodyRow,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
  have hg := mul_le_mul he hd (norm_nonneg _) ((norm_nonneg _).trans he)
  rw [norm_mul] at hg
  linarith only [hg]

theorem force_cell (ht : phaseOk τ) (i : Fin 13) :
    ‖cBody i τ‖ ≤ 3.2*((charge i:ℝ)/100*8 +
      ∫ x in Ioc (-1:ℝ) 1, term (M τ i) x) := by
  have hh := term_int (cm ht i)
  have ha : IntegrableOn (fun x => (charge i:ℝ)/100*4 + term (M τ i) x) (Ioc (-1:ℝ) 1) :=
    (integrable_const _).add hh
  rw [cBody,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  refine (norm_integral_le_of_norm_le (ha.const_mul 3.2) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact force_row ht (abs_le.mpr ⟨hx.1.le,hx.2⟩) i
  rw [integral_const_mul,integral_add (integrable_const _) hh,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioc]
  norm_num
  linarith

theorem sum_n (ht : phaseOk τ) (i : Fin 13) :
    (∫ x in Ioc (-1:ℝ) 1, term (N τ i) x) ≤ (charge i:ℝ)/100*114+0.24 := by
  have hb : (∫ x in Ioc (-1:ℝ) 1, term (N τ i) x) ≤
      ∫ _x in Ioc (-1:ℝ) 1, (charge i:ℝ)/100*57+0.12 := by
    apply setIntegral_mono_on (term_int (cn τ i)) (integrable_const _) measurableSet_Ioc
    intro x hx
    have h := abs_le.mpr ⟨hx.1.le,hx.2⟩
    exact (n_row ht h i).trans (add_le_add (mul_le_mul_of_nonneg_right
      (cell_rate ht h i) (by norm_num)) le_rfl)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc] at hb
  norm_num at hb
  linarith only [hb]

theorem body_sum (ht : phaseOk τ) : ‖∑ i, cBody i τ‖ ≤ 800 := by
  have hm := (norm_sum_le Finset.univ (fun i => cBody i τ)).trans
    (Finset.sum_le_sum (fun i _ => force_cell ht i))
  have hn := (summed ht).trans (Finset.sum_le_sum (fun i _ => sum_n ht i))
  have hc : (∑ i, (charge i:ℝ)) = 193 := by exact_mod_cast charges
  simp only [term,←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul,
    ←Finset.sum_div,hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hm hn
  norm_num at hn
  linarith only [hm,hn]

end Wits.Gaussian.V13.FixedPath.Sharper.Moment
end


/-! Bound all twelve endpoint contributions by retaining the source
density at the reference cut, including the perturbation radius. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath.Sharper.Moment
open Parameters V11 Flow
set_option maxRecDepth 45000
set_option maxHeartbeats 20000000
set_option Elab.async false
set_option autoImplicit false
variable {τ U : ℂ}

def seamRate (k : Fin 12) : ℕ :=
  if 5 ≤ k.val ∧ k.val ≤ 6 then 81 else if 4 ≤ k.val ∧ k.val ≤ 7 then 15 else 2

theorem seam_values : (∑ k, seamRate k) = 208 := by decide +kernel

theorem places : ∀ k : Fin 12,
    seamRate k = 81 ∨
    (seamRate k = 15 ∧ 99*(arcScale:ℤ) ≤ 10* |cutZ k.castSucc.succ|) ∨
    (seamRate k = 2 ∧ 16*(arcScale:ℤ) ≤ |cutZ k.castSucc.succ|) := by decide +kernel

theorem node_place (ht : phaseOk τ) (k : Fin 12) :
    |cutRef k.castSucc.succ| ≤ |(diskNode k.castSucc τ 1).re|+0.00536 := by
  have hn := (phase_changes ht (by norm_num : |(1:ℝ)|≤1) k.castSucc).1
  rw [diskNode_real] at hn
  have he := (point_identity pinned k.castSucc 1).2
  rw [sub_self,mul_zero] at he
  rw [←sub_eq_zero.mp he,switch_zero,Complex.ofReal_one] at hn
  have hv := (Complex.abs_re_le_norm _).trans hn
  rw [Complex.sub_re,Complex.ofReal_re,abs_sub_comm] at hv
  have ha := abs_sub_abs_le_abs_sub (cutRef k.castSucc.succ) (diskNode k.castSucc τ 1).re
  unfold phaseOk at ht
  linarith only [ha,hv,ht]

theorem middle (hi : |U.im| ≤ 0.00536) (hr : 9.8 ≤ |U.re|) : ‖cPdf U‖ ≤ 0.015 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hi 2
  have h' := pow_le_pow_left₀ (by norm_num) hr 2
  rw [sq_abs] at h h'
  have he : (-(U^2/50)).re ≤ -1.9 := by
    rw [Complex.neg_re,show (50:ℂ)=((50:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
      pow_two,Complex.mul_re]
    linarith only [h,h']
  have hm : Real.exp (-1.9) ≤ 0.18 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have ha := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 2
    rw [←Real.exp_nat_mul] at ha
    norm_num at ha
    have hb : Real.exp 0.1 ≤ 1.12 := (Real.exp_bound_div_one_sub_of_interval
      (by norm_num) (by norm_num)).trans (by norm_num)
    rw [show (1.9:ℝ) = 2-0.1 by norm_num, Real.exp_sub]
    rw [←mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
    linarith only [ha,hb]
  rw [cPdf,norm_mul,norm_div,Complex.norm_of_nonneg norm_pos.le,Complex.norm_ofNat,Complex.norm_exp]
  exact (mul_le_mul (div_le_div_of_nonneg_right density_limit (by norm_num))
    ((Real.exp_le_exp.mpr he).trans hm) (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem rate (ht : phaseOk τ) (k : Fin 12) :
    ‖cPdf (diskNode k.castSucc τ 1)‖ ≤ (seamRate k:ℝ)/1000 := by
  have hv := node_place ht k
  have hi := (phase_node_bounds ht (by norm_num : |(1:ℝ)|≤1) k.castSucc).2.1
  rw [Complex.ofReal_one] at hi
  rcases places k with h|⟨h,h₁⟩|⟨h,h₂⟩
  · rw [h]
    exact (cPdf_bound hi).trans (by norm_num)
  · have hw : 99 ≤ 10* |cutRef k.castSucc.succ| := by
      rw [cutRef,abs_div,abs_of_pos arith_scale,←mul_div_assoc,le_div_iff₀ arith_scale]
      exact_mod_cast h₁
    rw [h]
    exact (middle hi (by linarith only [hv,hw])).trans (by norm_num)
  have hw : 16 ≤ |cutRef k.castSucc.succ| := by
    rw [cutRef,abs_div,abs_of_pos arith_scale,le_div_iff₀ arith_scale]
    exact_mod_cast h₂
  rw [h]
  exact (density hi (by linarith only [hv,hw])).trans (by norm_num)

theorem seam_value (ht : phaseOk τ) (k : Fin 12) :
    ‖cSeam k τ‖ ≤ (seamRate k:ℝ)*29.48 := by
  have hj : ‖cJump false k τ‖ ≤ 22000 := by
    rw [cJump]
    exact (norm_sub_le _ _).trans ((add_le_add
      (row ht (by norm_num : |(1:ℝ)| ≤ 1) false k.castSucc)
      (row ht (by norm_num : |(-1:ℝ)| ≤ 1) false k.succ)).trans (by norm_num))
  rw [cSeam,norm_mul,norm_mul]
  exact (mul_le_mul (rate ht k)
    (mul_le_mul (switch_control ht _).1.le hj (norm_nonneg _) (by norm_num))
    (by positivity) (by positivity)).trans_eq (by ring)

theorem refined (ht : phaseOk τ) : ‖cForce τ‖ ≤ 7000 := by
  have hs := (norm_sum_le Finset.univ (fun k => cSeam k τ)).trans
    (Finset.sum_le_sum fun k _ => seam_value ht k)
  rw [←Finset.sum_mul,←Nat.cast_sum,seam_values] at hs
  rw [cForce]
  exact (norm_add_le _ _).trans ((add_le_add (body_sum ht) hs).trans (by norm_num))

end Wits.Gaussian.V13.FixedPath.Sharper.Moment
end

end
