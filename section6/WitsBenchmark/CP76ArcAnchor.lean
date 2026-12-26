/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP73Static
public import WitsBenchmark.V14PhaseEllipseRowsSize
public import WitsBenchmark.V14RefPrice_T
public import WitsBenchmark.V14PhaseEllipseStripQuadrature
public import WitsBenchmark.V14OuterE22Alignment
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase.Ellipse.Motion.ArcEdge
open Parameters V11 V13.Flow V13.FixedPath V13.Discrete
set_option maxRecDepth 26000
set_option maxHeartbeats 10500000
set_option Elab.async false
variable {x d : ℝ}

def edge (x : ℝ) := (1+|x|)*Real.exp (0.001*x^2)*gauss x
def comparable (x : ℝ) := (1.003/40000)*polyMajor 0 (0.9988*x)

theorem edge_positive (x : ℝ) : 0 < edge x := by
  exact mul_pos (by positivity) (bell_positive _)

theorem edge_bound (x : ℝ) : edge x ≤ comparable x := by
  have he : Real.exp (0.001*x^2)*gauss x ≤ gauss (0.9988*x) := by
    rw [gauss,gauss,mul_left_comm,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [sq_nonneg x])) norm_pos.le
  rw [edge,comparable,poly_eq,sub_zero,mul_assoc,←mul_assoc (1.003/40000)]
  refine mul_le_mul ?_ he (by exact mul_nonneg (Real.exp_pos _).le (bell_positive _).le)
    (by positivity)
  have h := sq_nonneg (|x|-1)
  rw [sub_sq,sq_abs] at h
  linarith only [h,sq_nonneg x]

theorem integral : Integrable edge ∧ (∫ x, edge x) ≤ 2.01 := by
  have h : (∫ x, comparable x) = (1.003/40000)*(|((0.9988:ℝ)⁻¹)| * 80000) := by
    unfold comparable
    rw [integral_const_mul,Measure.integral_comp_mul_left (polyMajor 0) (0.9988:ℝ),
      (major_integral 0).2,smul_eq_mul]
  have hn : Integrable comparable := by
    by_contra he
    rw [integral_undef he] at h
    norm_num at h
  have he : Continuous edge := by unfold edge gauss;fun_prop
  have hh : Integrable edge := hn.mono' he.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (edge_positive _)]
    exact edge_bound x)
  exact ⟨hh,(integral_mono hh hn (fun x => edge_bound x)).trans (by rw [h,abs_of_pos (by positivity)];norm_num)⟩

end Wits.Gaussian.V14.Phase.Ellipse.Motion.ArcEdge
end

end
section
-- WarmHead.lean
section
/-! Endpoint of the twelve-cell phase family. Chebyshev values and rates
at +1 are integer expressions before scaling. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Debit
set_option maxRecDepth 29000
set_option maxHeartbeats 15000000
set_option Elab.async false
set_option autoImplicit false

def power (k : ℕ) : List ℤ → ℤ
  | [] => 0
  | c::C => ((k:ℤ)^2)*c + power (k+1) C

def size (f : List ℤ → ℤ) : Polynomial → ℕ
  | [] => 0
  | c::C => (f c).natAbs + size f C

theorem sources : ∀ i : Fin 12,
    size List.sum (cells i) ≤ 45*scale ∧
    100*size (power 0) (cells i)*200000000000000000 ≤
      139*scale*329462462351828166 := by decide +kernel

def sumSeven (f : List ℤ → ℤ) (k : ℕ) : Polynomial → ℕ
  | [] => 0
  | c::C => 7^k*(f c).natAbs + sumSeven f (k+1) C

theorem disks : ∀ i : Fin 12,
    sumSeven List.sum 0 (cells i) ≤ 47*scale ∧
    100*sumSeven List.sum 1 (cells i).tail ≤ 181*scale ∧
    sumSeven (power 0) 0 (cells i)*200000000000000000 ≤
      3*scale*329462462351828166 ∧
    10*((cuts i.succ).sum-(cuts i.castSucc).sum) ≤ 122*(scale:ℤ) := by decide +kernel

theorem arg_end : argument phase = 1 := by norm_num [argument,phase]

theorem zero_eval (C : List ℤ) (k : ℕ) :
    evaluate 1 ordinate k C = ordinate C.sum := by
  induction C generalizing k with
  | nil => simp [evaluate,ordinate]
  | cons c C ih =>
    rw [evaluate,List.sum_cons,ih,cheb_one]
    unfold ordinate
    push_cast
    ring

theorem aux_end (k : ℕ) : aux k 1 = k := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [aux]
  | one => norm_num [aux]
  | more k hl hr =>
    rw [aux,hl,hr]
    push_cast
    ring

theorem slope_end (C : List ℤ) (k : ℕ) : slope k C 1 = ordinate (power k C) := by
  induction C generalizing k with
  | nil => simp [power,ordinate,slope]
  | cons c C ih =>
    rw [power,slope,ih,aux_end]
    unfold ordinate
    push_cast
    ring

def ds (j : Fin 13) := ordinate (power 0 (cuts j))*factor
def dz (i : Fin 12) (z : ℝ) :=
  evaluate z (fun c => ordinate (power 0 c)) 0 (cells i)*factor
def xs (j : Fin 13) := ordinate (cuts j).sum
def ys (i : Fin 12) (z : ℝ) :=
  evaluate z (fun c : List ℤ => ordinate c.sum) 0 (cells i)

theorem center (i : Fin 12) (z : ℝ) : trial (cells i) (argument phase) z = ys i z := by
  rw [trial,arg_end,show evaluate 1 ordinate 0 = (fun c : List ℤ => ordinate c.sum) from
    funext (fun C => zero_eval C 0)]
  rfl

theorem edge (j : Fin 13) : location j (argument phase) = xs j := by
  rw [location,curve,arg_end,zero_eval]
  rfl

theorem rate_end (C : List ℤ) :
    HasDerivAt (fun θ => curve C (argument θ)) (ordinate (power 0 C)*factor) phase := by
  have h := (evaluate_derivative 0 C (argument phase)).comp phase (rate phase)
  rw [arg_end,slope_end] at h
  exact h

theorem velocity_end (C : Polynomial) (k : ℕ) (z : ℝ) :
    HasDerivAt (fun θ => evaluate z (evaluate (argument θ) ordinate 0) k C)
      (evaluate z (fun c => ordinate (power 0 c)) k C*factor) phase := by
  induction C generalizing k with
  | nil => simp only [evaluate,zero_mul];exact hasDerivAt_const _ _
  | cons c C ih =>
    simp only [evaluate,add_mul,mul_assoc]
    exact ((rate_end c).const_mul (cheb k z)).add (ih (k+1))

theorem size_bound (f : List ℤ → ℤ) (C : Polynomial) (k : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    |evaluate z (fun c => ordinate (f c)) k C| ≤ ((size f C:ℕ):ℝ)/(scale:ℝ) := by
  induction C generalizing k with
  | nil => simp [size,evaluate]
  | cons c C ih =>
    rw [size,Nat.cast_add,add_div,evaluate]
    apply (abs_add_le _ _).trans
    refine add_le_add ?_ (ih (k+1))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cheb_bounded k hz)).trans (ordinate_le _)

theorem signal_bound (i : Fin 12) {z : ℝ} (hz : |z| ≤ 1) : |ys i z| ≤ 45 := by
  apply (size_bound List.sum (cells i) 0 hz).trans
  rw [div_le_iff₀ (by norm_num [scale])]
  exact_mod_cast (sources i).1

theorem speed_bound (i : Fin 12) {z : ℝ} (hz : |z| ≤ 1) : |dz i z| ≤ 1.39 := by
  rw [dz,abs_mul,abs_of_pos (show 0 < factor by norm_num [factor])]
  apply (mul_le_mul_of_nonneg_right (size_bound (power 0) (cells i) 0 hz)
    (show 0 ≤ factor by norm_num [factor])).trans
  have h := (Nat.cast_le (α:=ℝ)).mpr (sources i).2
  unfold scale at h
  push_cast at h
  norm_num [scale,factor]
  linarith only [h]

theorem cut_bound (j : Fin 13) : |ds j| < 1.34 := by
  have h := cut_speed (θ:=phase) (by norm_num [phase]) j
  have he : deriv (fun θ => location j (argument θ)) phase = ds j := (rate_end (cuts j)).deriv
  rwa [he] at h

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmContour.lean
section
/-! Complex bounds for the twelve endpoint polynomials. Only the circle
used by the source quadrature estimate is needed. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Debit
set_option maxRecDepth 29000
set_option maxHeartbeats 17000000
set_option Elab.async false
set_option autoImplicit false

def basisC : ℕ → ℂ → ℂ
 | 0,_ => 1
 | 1,z => z
 | k+2,z => 2*z*basisC (k+1) z - basisC k z

theorem smooth_basis (k : ℕ) : Differentiable ℂ (basisC k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact differentiable_const _
  | one => exact differentiable_id
  | more k h₁ h₂ =>
    rw [show basisC (k+2) = fun z => 2*z*basisC (k+1) z - basisC k z from funext fun _ => by rw [basisC]]
    exact (((differentiable_const _).mul differentiable_id).mul h₂).sub h₁

theorem real_basis (k : ℕ) (x : ℝ) : basisC k x = (cheb k x:ℂ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [basisC,cheb]
  | one => simp [basisC,cheb]
  | more k h₁ h₂ =>
    rw [basisC,recur,h₁,h₂]
    push_cast
    rfl

theorem seven (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 3.1) : ‖basisC k z‖ ≤ 7^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [basisC]
  | one => rw [basisC,pow_one];exact hz.trans (by norm_num)
  | more k h₁ h₂ =>
    rw [basisC]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num)) h₂
      (norm_nonneg _) (by norm_num)) h₁).trans ?_
    rw [pow_succ _ (k+1),pow_succ]
    linarith only [show 0 ≤ (7:ℝ)^k by positivity]

def contour (f : List ℤ → ℤ) (C : Polynomial) (k : ℕ) (z : ℂ) :=
  match C with
  | [] => 0
  | c::D => basisC k z * (ordinate (f c):ℂ) + contour f D (k+1) z

theorem contour_diff (f : List ℤ → ℤ) (C : Polynomial) (k : ℕ) :
    Differentiable ℂ (contour f C k) := by
  induction C generalizing k with
  | nil => exact differentiable_const _
  | cons c C ih => exact ((smooth_basis k).mul (differentiable_const _)).add (ih (k+1))

theorem contour_real (f : List ℤ → ℤ) (C : Polynomial) (k : ℕ) (x : ℝ) :
    contour f C k x = (evaluate x (fun c => ordinate (f c)) k C:ℂ) := by
  induction C generalizing k with
  | nil => simp [contour,evaluate]
  | cons c C ih =>
    rw [contour,evaluate,real_basis,ih]
    push_cast
    rfl

theorem contour_size (f : List ℤ → ℤ) (C : Polynomial) (k : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ 3.1) :
    ‖contour f C k z‖ ≤ ((sumSeven f k C:ℕ):ℝ)/(scale:ℝ) := by
  induction C generalizing k with
  | nil => simp [contour,sumSeven]
  | cons c C ih =>
    rw [contour,sumSeven,Nat.cast_add,add_div,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    apply (norm_add_le _ _).trans
    refine add_le_add ?_ (ih (k+1))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_div_assoc]
    exact mul_le_mul (seven k hz) (ordinate_le _) (abs_nonneg _) (by positivity)

theorem imaginary (f : List ℤ → ℤ) (C : Polynomial) (z : ℂ) :
    (contour f C 0 z).im = (contour f C.tail 1 z).im := by
  cases C <;> simp [contour,basisC]

def Uc (i : Fin 12) (z : ℂ) := contour List.sum (cells i) 0 z
def Vc (i : Fin 12) (z : ℂ) := contour (power 0) (cells i) 0 z * (factor:ℂ)

theorem complex_values (i : Fin 12) (x : ℝ) :
    Uc i x = (ys i x:ℂ) ∧ Vc i x = (dz i x:ℂ) := by
  rw [Uc,Vc,ys,dz,contour_real,contour_real,Complex.ofReal_mul]
  exact ⟨rfl,rfl⟩

theorem complex_disc (i : Fin 12) {z : ℂ} (hz : ‖z‖ ≤ 3.1) :
    ‖Uc i z‖ ≤ 47 ∧ |(Uc i z).im| ≤ 1.81 ∧ ‖Vc i z‖ ≤ 3 := by
  obtain ⟨ha,hb,hc,_⟩ := disks i
  refine ⟨(contour_size List.sum (cells i) 0 hz).trans ?_,?_,?_⟩
  · rw [div_le_iff₀ (by norm_num [scale])]
    exact_mod_cast ha
  · rw [Uc,imaginary]
    apply (Complex.abs_im_le_norm _).trans
    apply (contour_size List.sum (cells i).tail 1 hz).trans
    rw [div_le_iff₀ (by norm_num [scale])]
    have h := (Nat.cast_le (α:=ℝ)).mpr hb
    push_cast at h
    linarith only [h]
  rw [Vc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < factor by norm_num [factor])]
  apply (mul_le_mul_of_nonneg_right (contour_size (power 0) (cells i) 0 hz)
    (show 0 ≤ factor by norm_num [factor])).trans
  have h := (Nat.cast_le (α:=ℝ)).mpr hc
  unfold scale at h
  push_cast at h
  norm_num [factor,scale]
  linarith only [h]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end

end
section
-- WarmTwelvePhase.lean
section
/-! A frozen decoder at any admissible phase. Comparison against this
decoder gives the first derivative of the actual refitted price. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

variable {a θ : ℝ}
def receiver (a : ℝ) := V13.Flow.postAt (C a) (dens classical) 0

theorem fitted_signal (ha : Allowed a) :
    Gaussian.post ((mu classical 44).map (U a)) = receiver a := by
  have hsig : Measurable (U a) := meas _ (fun i => (smooth _ _ _ i).continuous)
  have hh := posterior (by norm_num : (0:ℝ)<44) (valid ha) (blocks a)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) classical
  rw [initial] at hh
  refine Eq.trans ?_ hh
  funext y
  rw [conditional_expectation hsig]
  simp only [V13.FixedPath.post,V13.FixedPath.mass,V13.FixedPath.avg,V13.FixedPath.factor,
    V13.FixedPath.bell,V13.FixedPath.atTime,V13.FixedPath.position,zero_mul,add_zero,sub_zero]

theorem ordered_at (ha : Allowed a) (i : Fin 12) :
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

def density (a : ℝ) (i : Fin 12) (θ z : ℝ) :=
  span i θ * (row 0.04 (R (receiver a)) (X i θ z) (V i θ z) * dens classical (X i θ z))
def slopeDensity (a : ℝ) (i : Fin 12) (θ z : ℝ) :=
  fderiv ℝ (Function.uncurry (density a i)) (θ,z) ((1:ℝ),(0:ℝ))
def price (a θ : ℝ) := ∑ i : Fin 12, ∫ z in (-1:ℝ)..1, density a i θ z
def speedPrice (a : ℝ) := ∑ i : Fin 12, ∫ z in (-1:ℝ)..1, slopeDensity a i a z

theorem density_smooth (ha : Allowed a) (i : Fin 12) :
    ContDiff ℝ 1 (Function.uncurry (density a i)) := by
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
  have hv := V_smooth i
  exact hs.mul (((contDiff_const.mul ((hv.sub hx).pow 2)).add
    ((risk_cont ha).comp hv)).mul (hf.comp hx))

theorem density_derivative (ha : Allowed a) (i : Fin 12) (θ z : ℝ) :
    HasDerivAt (fun t => density a i t z) (slopeDensity a i θ z) θ := by
  have h := ((density_smooth ha i).differentiable one_ne_zero (θ,z)).hasFDerivAt
  exact h.comp_hasDerivAt θ ((hasDerivAt_id' θ).prodMk (hasDerivAt_const θ z))

theorem branch_derivative (ha : Allowed a) (i : Fin 12) :
    HasDerivAt (fun θ => ∫ z in (-1:ℝ)..1, density a i θ z)
      (∫ z in (-1:ℝ)..1, slopeDensity a i a z) a := by
  have hd : Continuous (Function.uncurry (slopeDensity a i)) :=
    ((density_smooth ha i).continuous_fderiv (by simpa using le_rfl)).clm_apply continuous_const
  exact V13.Flow.fixed_interval (density_smooth ha i).continuous hd (density_derivative ha i) a (-1) 1

theorem price_rate (ha : Allowed a) : HasDerivAt (price a) (speedPrice a) a :=
  HasDerivAt.sum (u:=Finset.univ) (A:=fun i θ => ∫ z in (-1:ℝ)..1, density a i θ z)
    (fun i _ => branch_derivative ha i)

theorem valid_fit (ha : Allowed a) (θ : ℝ) : Admissible (mu classical 44) (U θ) (receiver a) := by
  obtain ⟨M,h⟩ := signal_data classical (by norm_num : (0:ℝ)<44) (C θ)
    (fun _ => short θ) 0
  rw [initial] at h
  have hx : ∀ᵐ x ∂mu classical 44, |x| ≤ 44 := by
    filter_upwards [ae_restrict_mem (μ:=classical.source)
      (measurableSet_Icc (a:=(-44:ℝ)) (b:=44))] with x hw
    exact abs_le.mpr hw
  obtain ⟨B,_,hB⟩ := receiver_bound ha
  have hm := (receiver_cont ha).measurable
  refine ⟨h.first,hm,?_,finite_estimation (B:=max M B)
    h.first hm (h.bounds.mono fun _ hh => hh.1.trans (le_max_left _ _))
    (fun y => (hB y).trans (le_max_right _ _))⟩
  exact V13.FixedPath.average_integrable (effort_data h (by norm_num) hx)
    (F:=fun w => w.1^2) (by fun_prop)

theorem frozen_cost (ha : Allowed a) (hθ : Allowed θ) :
    J (mu classical 44) 0.04 (U θ) (receiver a) = price a θ := by
  have hs := valid_fit ha θ
  rw [finite_J_row hs]
  exact price_law hθ (row 0.04 (R (receiver a)))
    ((hs.effort.const_mul 0.04).add hs.est.integral_prod_left)

theorem actual_cost (ha : Allowed a) : price12 classical a = price a a := by
  rw [←frozen_cost ha ha,←fitted_signal ha]
  rfl

theorem actual_rate (ha : Allowed a) (hd : DifferentiableAt ℝ (price12 classical) a) :
    deriv (price12 classical) a = speedPrice a := by
  have hn : ∀ᶠ θ in 𝓝 a, Allowed θ := by
    unfold Allowed
    rw [eventually_all]
    exact fun i => (isOpen_lt continuous_const
      ((short_cont i.succ).continuous.sub (short_cont i.castSucc).continuous)).mem_nhds (ha i)
  have hm : IsLocalMax (fun t => price12 classical t - price a t) a := by
    change ∀ᶠ t in 𝓝 a, price12 classical t - price a t ≤ price12 classical a - price a a
    rw [actual_cost ha,sub_self]
    filter_upwards [hn] with t ht
    rw [sub_nonpos,←frozen_cost ha ht]
    exact finite_refit (restricted classical (by norm_num : (0:ℝ)<44)) (valid_fit ha t) _
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hd.hasDerivAt.sub (price_rate ha)))

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmLiteral.lean
section
/-! Literal integrals for the independent price comparison at d. The
normalised coordinate is fixed in the derivative. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

theorem pin_ok : Allowed phase := short_width (by norm_num [phase]) (by norm_num [phase])
def h := receiver phase
def widthRate (i : Fin 12) := (ds i.succ-ds i.castSucc)/2
def midRate (i : Fin 12) := (ds i.succ+ds i.castSucc)/2
def xRate (i : Fin 12) (z : ℝ) := widthRate i*z + midRate i
def q (i : Fin 12) (z : ℝ) :=
  widthRate i/span i phase - X i phase z * xRate i z / 25
def costAt (u : ℝ) := ∫ y, (u-h y)^2 * V13.Flow.gauss (y-u)
def changeAt (u v r : ℝ) :=
  ∫ y, V13.Flow.gauss (y-u) * ((r+(y-u)*v)*(u-h y)^2+2*v*(u-h y))
def costCell (i : Fin 12) (z : ℝ) :=
  let x := X i phase z
  let u := ys i z
  span i phase * ((0.04*(u-x)^2 + costAt u) * dens classical x)
def rateCell (i : Fin 12) (z : ℝ) :=
  let x := X i phase z
  let u := ys i z
  span i phase * ((0.04 * (q i z * (u-x)^2 + 2*(u-x)*(dz i z-xRate i z)) +
    changeAt u (dz i z) (q i z)) * dens classical x)

theorem growth : ∃ B, 0 ≤ B ∧ ∀ y, |h y| ≤ 2*|y|+B := by
  obtain ⟨B,hb,hh⟩ := receiver_bound pin_ok
  exact ⟨B,hb,fun y => (hh y).trans (le_add_of_nonneg_left (by positivity))⟩

theorem loss_eq (u : ℝ) : costAt u = R h u := by
  have hh : Continuous h := receiver_cont pin_ok
  rw [translated _ hh.measurable,costAt]
  simp only [V13.Flow.gauss_eq]

theorem loss_rate (u v r : ℝ) :
    changeAt u v r = r*R h u + v*(unitFactor*∫ y, riskD h u y) := by
  obtain ⟨B,hb,hg⟩ := growth
  have hh : Continuous h := receiver_cont pin_ok
  have hv : Integrable (riskD h u) := by
    refine (riskMaj_int B u).mono' ?_ (.of_forall fun y => riskD_bound hb hg (by norm_num))
    apply Continuous.aestronglyMeasurable
    unfold riskD W
    fun_prop
  have hc : Integrable (fun y => (u-h y)^2 * V13.Flow.gauss (y-u)) := by
    simp only [V13.Flow.gauss_eq]
    exact translated_int _ hh.measurable (R_integrable hh hb hg u)
  rw [←loss_eq,costAt,←integral_const_mul,←integral_const_mul,←integral_const_mul,
    ←integral_add (hc.const_mul r) ((hv.const_mul unitFactor).const_mul v),changeAt]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [V13.Flow.gauss,riskD,W,neg_div]
  ring

theorem pdf_rate (x : ℝ) : HasDerivAt (dens classical) (-x/25 * dens classical x) x := by
  rw [show dens classical = fun t => (Real.sqrt (2*Real.pi))⁻¹/5 * Real.exp (-(t^2)/50)
    from funext (dens_eq rfl)]
  refine HasDerivAt.congr_deriv ((((((hasDerivAt_id' x).fun_pow 2).fun_neg).div_const 50).exp).const_mul
    ((Real.sqrt (2*Real.pi))⁻¹/5)) (Eq.symm ?_)
  ring

theorem width_rate (i : Fin 12) : HasDerivAt (span i) (widthRate i) phase :=
  ((rate_end (cuts i.succ)).sub (rate_end (cuts i.castSucc))).div_const 2

theorem physical_rate (i : Fin 12) (z : ℝ) :
    HasDerivAt (fun θ => X i θ z) (xRate i z) phase := by
  have hm : HasDerivAt (mid i) (midRate i) phase :=
    ((rate_end (cuts i.succ)).add (rate_end (cuts i.castSucc))).div_const 2
  exact ((width_rate i).mul_const z).add hm

theorem profile_rate (i : Fin 12) (z : ℝ) :
    HasDerivAt (fun θ => V i θ z) (dz i z) phase := velocity_end (cells i) 0 z

theorem signal_eq (i : Fin 12) (z : ℝ) : V i phase z = ys i z := center i z

theorem costCell_eq (i : Fin 12) (z : ℝ) : density phase i phase z = costCell i z := by
  simp only [density,signal_eq,costCell,loss_eq,row,h]

theorem rateCell_eq (i : Fin 12) (z : ℝ) : slopeDensity phase i phase z = rateCell i z := by
  have hx := physical_rate i z
  have hv := profile_rate i z
  have hf := (pdf_rate (X i phase z)).comp phase hx
  obtain ⟨B,hb,hg⟩ := growth
  have hr := (risk_derivative (show Continuous h from receiver_cont pin_ok) hb hg
    (V i phase z)).comp phase hv
  have hc := (((hv.fun_sub hx).fun_pow 2).const_mul 0.04).fun_add hr
  have he := (density_derivative pin_ok i phase z).unique ((width_rate i).fun_mul (hc.fun_mul hf))
  rw [he]
  have hw : span i phase ≠ 0 := by unfold span; linarith only [pin_ok i]
  simp only [Function.comp_def,signal_eq,rateCell,loss_rate,q,row,h,Nat.reduceSub,Nat.cast_ofNat,pow_one]
  field_simp
  ring

def priceTrial := ∑ i : Fin 12, ∫ z in (-1:ℝ)..1, costCell i z
def rateTrial := ∑ i : Fin 12, ∫ z in (-1:ℝ)..1, rateCell i z

theorem price_literal : price12 classical phase = priceTrial := by
  rw [actual_cost pin_ok]
  simp only [price,priceTrial,costCell_eq]

theorem rate_literal (hd : DifferentiableAt ℝ (price12 classical) phase) :
    deriv (price12 classical) phase = rateTrial := by
  rw [actual_rate pin_ok hd]
  simp only [speedPrice,rateTrial,rateCell_eq]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmBounds.lean
section
/-! Real node bounds at the endpoint, including the logarithmic
derivative of the source density times the interval Jacobian. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

theorem blend {u v A z : ℝ} (hu : |u| ≤ A) (hv : |v| ≤ A) (hz : |z| ≤ 1) :
    |(u-v)/2*z+(u+v)/2| ≤ A := by
  have hl : 0 ≤ 1-z := sub_nonneg.mpr (abs_le.mp hz).2
  have hr : 0 ≤ 1+z := by linarith only [(abs_le.mp hz).1]
  rw [show (u-v)/2*z+(u+v)/2 = (1+z)*(u/2)+(1-z)*(v/2) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hl,abs_div,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_left hu hr,mul_le_mul_of_nonneg_left hv hl]

theorem center_bound (j : Fin 13) : |short phase j| ≤ 44 := by
  have hm : Monotone (short phase) :=
    Fin.monotone_iff_le_succ.mpr fun i => by linarith only [pin_ok i]
  have hl := hm (Fin.zero_le j)
  have hr : short phase j ≤ short phase 12 := hm (Fin.le_last _)
  rw [(short_ends phase).1] at hl
  rw [(short_ends phase).2] at hr
  exact abs_le.mpr ⟨hl,hr⟩

theorem physical_bounds (i : Fin 12) {z : ℝ} (hz : |z| ≤ 1) :
    |X i phase z| ≤ 44 ∧ |xRate i z| ≤ 1.34 ∧ |widthRate i| ≤ 1.34 := by
  have hr := (cut_bound i.succ).le
  have hl := (cut_bound i.castSucc).le
  refine ⟨blend (center_bound i.succ) (center_bound i.castSucc) hz,blend hr hl hz,?_⟩
  rw [widthRate,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [abs_sub (ds i.succ) (ds i.castSucc),hl,hr]

theorem q_bound (i : Fin 12) {z : ℝ} (hz : |z| ≤ 1) : |q i z| < 6 := by
  obtain ⟨hx,hv,hw⟩ := physical_bounds i hz
  have hp : 0.5 < span i phase := by unfold span;linarith only [pin_ok i]
  have hs : 0 < span i phase := by linarith only [hp]
  have hh : |widthRate i / span i phase| ≤ 2.68 := by
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
    linarith only [hp,hw]
  apply (abs_sub _ _).trans_lt
  rw [abs_div (X i phase z * xRate i z),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<25)]
  linarith only [hh,mul_le_mul hx hv (abs_nonneg _) (by norm_num)]

theorem real_nodes (i : Fin 12) {z : ℝ} (hz : |z| ≤ 1) :
    |X i phase z| ≤ 44 ∧ |xRate i z| < 9 ∧ |ys i z| ≤ 45 ∧ |dz i z| < 3 ∧ |q i z| < 6 := by
  obtain ⟨hx,hv,_⟩ := physical_bounds i hz
  exact ⟨hx,hv.trans_lt (by norm_num),signal_bound i hz,
    (speed_bound i hz).trans_lt (by norm_num),q_bound i hz⟩

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmRiskContour.lean
section
/-! Two Gaussian row transforms provide holomorphic extensions for the
price and its derivative at the decoder fitted to the true source. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

theorem bounded_signal (x : ℝ) : |U phase x| ≤ 45 := by
  by_cases hc : ∃ i : Fin 12, x ∈ Ioc (short phase i.castSucc) (short phase i.succ)
  · obtain ⟨i,hi⟩ := hc
    rw [U,one_cell (valid pin_ok) (blocks phase) (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) hi]
    rw [u,center]
    apply signal_bound
    have hp : 0 < short phase i.succ - short phase i.castSucc := by linarith only [pin_ok i]
    rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith only [hi.1,hi.2]
  push_neg at hc
  simp only [U,assemble,indicator_of_notMem (hc _),Finset.sum_const_zero,abs_zero]
  norm_num

theorem h_cont : Continuous h := receiver_cont pin_ok

theorem h_bound (y : ℝ) : |h y| ≤ 45 := by
  have hm : Measurable (U phase) := meas _ (fun i => (smooth _ _ _ i).continuous)
  let ν := (mu classical 44).map (U phase)
  have he : ∀ᵐ t ∂ν, |t| ≤ 45 :=
    (ae_map_iff hm.aemeasurable (measurableSet_le measurable_id.abs measurable_const)).mpr
      (.of_forall bounded_signal)
  have hi : Integrable (W y) ν := by
    apply (integrable_const (1:ℝ)).mono' (Wcont y).aestronglyMeasurable
    exact .of_forall fun u => by rw [Real.norm_eq_abs,abs_of_pos (Wpos y u)];exact Wle y u
  have hz : 0 ≤ Z ν y := integral_nonneg fun u => (Wpos y u).le
  rw [h,receiver,←show Gaussian.post ν = V13.Flow.postAt (C phase) (dens classical) 0 from
    fitted_signal pin_ok,Gaussian.post]
  by_cases hp : Z ν y = 0
  · rw [hp,div_zero,abs_zero];norm_num
  rw [abs_div,abs_of_pos (lt_of_le_of_ne hz (Ne.symm hp)),div_le_iff₀ (lt_of_le_of_ne hz (Ne.symm hp)),
    ←Real.norm_eq_abs,Z,←integral_const_mul,M]
  refine norm_integral_le_of_norm_le (hi.const_mul 45) ?_
  filter_upwards [he] with u hu
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Wpos y u)]
  exact mul_le_mul_of_nonneg_right hu (Wpos y u).le

open Phase.Ellipse
def column (s : Bool) (y : ℝ) := if s then h y else 1
def Jc (d s : Bool) (z : ℂ) := ∫ y, Phase.Ellipse.rowValue d h (column s) z y
def Ic (d : Bool) (z : ℂ) := z * Jc d false z - Jc d true z
def priceC (z : ℂ) := Ic false z
def derivC (z : ℂ) := Ic true z + Jc false false z

theorem column_cont (s : Bool) : Continuous (column s) := by
  cases s
  · exact continuous_const
  exact h_cont

theorem column_cap (s : Bool) (y : ℝ) : |column s y| ≤ columnMax y := by
  apply le_trans _ (columnMax_large y)
  cases s
  · norm_num [column]
  exact (h_bound y).trans (by norm_num)

theorem row_int (d s : Bool) (z : ℂ) : Integrable (Phase.Ellipse.rowValue d h (column s) z) :=
  row_integrable d h_cont (column_cont s) h_bound (column_cap s) z

theorem Jc_diff (d s : Bool) : Differentiable ℂ (Jc d s) :=
  analytic_integral d h_cont (column_cont s) h_bound (column_cap s)

theorem Ic_diff (d : Bool) : Differentiable ℂ (Ic d) :=
  (differentiable_id.mul (Jc_diff d false)).sub (Jc_diff d true)

theorem cost_diff : Differentiable ℂ priceC := Ic_diff false

theorem rate_diff : Differentiable ℂ derivC := (Ic_diff true).add (Jc_diff false false)

theorem Jc_bound (d s : Bool) {z : ℂ} (hz : ‖z‖ ≤ 47) (hi : |z.im| ≤ 1.81) :
    ‖Jc d s z‖ ≤ 1e19 := by
  have hb := norm_integral_le_of_norm_le ((shifts_integral z.re).1.const_mul (10:ℝ))
    (.of_forall fun y => source_test_bound hz hi (h_bound y) (column_cap s y) d)
  rw [integral_const_mul] at hb
  exact hb.trans (by linarith only [(shifts_integral z.re).2])

theorem Ic_bound (d : Bool) {z : ℂ} (hz : ‖z‖ ≤ 47) (hi : |z.im| ≤ 1.81) :
    ‖Ic d z‖ ≤ 4.8e20 := by
  unfold Ic
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add (mul_le_mul hz (Jc_bound d false hz hi) (norm_nonneg _) (by norm_num))
    (Jc_bound d true hz hi)).trans (by norm_num)

theorem cost_bound {z : ℂ} (hz : ‖z‖ ≤ 47) (hi : |z.im| ≤ 1.81) :
    ‖priceC z‖ ≤ 4.8e20 := Ic_bound false hz hi

theorem rate_bound {z : ℂ} (hz : ‖z‖ ≤ 47) (hi : |z.im| ≤ 1.81) :
    ‖derivC z‖ ≤ 5e20 :=
  (norm_add_le _ _).trans ((add_le_add (Ic_bound true hz hi)
    (Jc_bound false false hz hi)).trans (by norm_num))

theorem cost_real (r : ℝ) : priceC r = (costAt r:ℂ) := by
  rw [priceC,Ic,Jc,Jc,←integral_const_mul,
    ←integral_sub ((row_int false false r).const_mul (r:ℂ)) (row_int false true r),
    costAt,←integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Phase.Ellipse.rowValue,column,testFactor,Bool.false_eq_true,if_false,if_true,←Complex.ofReal_sub,
    V13.FixedPath.real_phi]
  push_cast
  ring

theorem rate_real (r : ℝ) : derivC r = ((unitFactor * ∫ y, riskD h r y:ℝ):ℂ) := by
  have hi : Integrable (fun y => (r:ℂ)*Phase.Ellipse.rowValue true h (column false) r y -
      Phase.Ellipse.rowValue true h (column true) r y) :=
    ((row_int true false r).const_mul (r:ℂ)).sub (row_int true true r)
  rw [derivC,Ic,Jc,Jc,Jc,←integral_const_mul,
    ←integral_sub ((row_int true false r).const_mul (r:ℂ)) (row_int true true r),
    ←integral_add hi
      (row_int false false r),←integral_const_mul,←integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [Phase.Ellipse.rowValue,column,testFactor,Bool.false_eq_true,if_false,if_true,←Complex.ofReal_sub,
    V13.FixedPath.real_phi,V13.Flow.gauss,riskD,W,neg_div]
  push_cast
  ring

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmComplexCosts.lean
section
/-! Analytic continuation of the true fitted price and its phase rate
in the source coordinate, with an explicit circle bound. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

open Phase.Ellipse Phase.Ellipse.Motion
def left (i : Fin 12) := short phase i.castSucc
def right (i : Fin 12) := short phase i.succ
def Xc (i : Fin 12) (z : ℂ) := affine (left i) (right i) z
def Yc (i : Fin 12) (z : ℂ) := (widthRate i:ℂ)*z + (midRate i:ℂ)
def Qc (i : Fin 12) (z : ℂ) :=
  ((widthRate i/span i phase:ℝ):ℂ) - Xc i z * Yc i z / 25
def Pc (i : Fin 12) (z : ℂ) := Moving.Matrix.jac (left i) (right i) z *
  (((0.04:ℝ):ℂ)*(Uc i z - Xc i z)^2 + priceC (Uc i z))
def Dc (i : Fin 12) (z : ℂ) := Moving.Matrix.jac (left i) (right i) z *
  (((0.04:ℝ):ℂ)*(Qc i z * (Uc i z-Xc i z)^2 +
    2*(Uc i z-Xc i z)*(Vc i z-Yc i z)) +
      (Qc i z * priceC (Uc i z) + Vc i z * derivC (Uc i z)))

theorem Xc_real (i : Fin 12) (z : ℝ) : Xc i z = (X i phase z:ℂ) := by
  simp only [Xc,affine,left,right,X,span,mid,Complex.ofReal_add,Complex.ofReal_mul]

theorem Yc_real (i : Fin 12) (z : ℝ) : Yc i z = (xRate i z:ℂ) := by
  simp only [Yc,xRate,Complex.ofReal_add,Complex.ofReal_mul]

theorem Qc_real (i : Fin 12) (z : ℝ) : Qc i z = (q i z:ℂ) := by
  rw [Qc,Xc_real,Yc_real,q]
  push_cast
  rfl

theorem jac_real (i : Fin 12) (z : ℝ) :
    Moving.Matrix.jac (left i) (right i) z =
      ((span i phase * dens classical (X i phase z):ℝ):ℂ) := by
  rw [Moving.Matrix.jac_real (p:=classical) rfl,Moving.Matrix.mapped,add_comm (left i) (right i)]
  rfl

theorem Pc_real (i : Fin 12) (z : ℝ) : Pc i z = (costCell i z:ℂ) := by
  rw [Pc,jac_real,(complex_values i z).1,Xc_real,cost_real,costCell]
  push_cast
  ring

theorem Dc_real (i : Fin 12) (z : ℝ) : Dc i z = (rateCell i z:ℂ) := by
  simp only [Dc,jac_real,Qc_real,Yc_real,Xc_real,(complex_values i z).1,(complex_values i z).2,
    cost_real,rate_real,rateCell,loss_rate,loss_eq]
  push_cast
  ring

theorem Uc_diff (i : Fin 12) : Differentiable ℂ (Uc i) := contour_diff _ _ _

theorem Vc_diff (i : Fin 12) : Differentiable ℂ (Vc i) :=
  (contour_diff _ _ _).mul (differentiable_const _)

theorem Xc_diff (i : Fin 12) : Differentiable ℂ (Xc i) := by unfold Xc affine;fun_prop

theorem Yc_diff (i : Fin 12) : Differentiable ℂ (Yc i) := by unfold Yc;fun_prop

theorem Qc_diff (i : Fin 12) : Differentiable ℂ (Qc i) :=
  (differentiable_const _).sub (((Xc_diff i).mul (Yc_diff i)).div_const _)

theorem Pc_diff (i : Fin 12) : Differentiable ℂ (Pc i) := by
  apply (Moving.Matrix.jac_diff (left i) (right i)).mul
  exact ((differentiable_const _).mul (((Uc_diff i).sub (Xc_diff i)).pow 2)).add
    (cost_diff.comp (Uc_diff i))

theorem Dc_diff (i : Fin 12) : Differentiable ℂ (Dc i) := by
  have he := (Uc_diff i).sub (Xc_diff i)
  apply (Moving.Matrix.jac_diff (left i) (right i)).mul
  exact ((differentiable_const _).mul
    (((Qc_diff i).mul (he.pow 2)).add (((differentiable_const _).mul he).mul
      ((Vc_diff i).sub (Yc_diff i))))).add
        (((Qc_diff i).mul (cost_diff.comp (Uc_diff i))).add
          ((Vc_diff i).mul (rate_diff.comp (Uc_diff i))))

theorem lengths (i : Fin 12) : left i < right i ∧ right i - left i < 13.1 := by
  constructor
  · unfold left right;linarith only [pin_ok i]
  change location i.succ (argument phase) - location i.castSucc (argument phase) < _
  rw [edge,edge,xs,xs,ordinate,ordinate]
  have he := (Int.cast_le (R:=ℝ)).mpr (disks i).2.2.2
  unfold scale at he ⊢
  push_cast at he ⊢
  linarith only [he]

theorem physical_circle (i : Fin 12) {z : ℂ} (hz : ‖z‖ ≤ 3.1) :
    ‖Xc i z‖ ≤ 70 ∧ ‖Yc i z‖ ≤ 6 ∧ ‖Qc i z‖ ≤ 25 := by
  have hspan : |span i phase| ≤ 6.55 := by
    have ha := lengths i
    unfold left right at ha
    rw [span,abs_le]
    constructor <;> linarith only [ha.1,ha.2]
  have hmid : |mid i phase| ≤ 44 := by
    have h₁ := abs_le.mp (center_bound i.succ)
    have h₂ := abs_le.mp (center_bound i.castSucc)
    rw [mid,abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  have hx : ‖Xc i z‖ ≤ 70 := by
    change ‖(span i phase:ℂ)*z + (mid i phase:ℂ)‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul hspan hz (norm_nonneg _) (by norm_num)) hmid).trans (by norm_num)
  obtain ⟨_,hv,hw⟩ := physical_bounds i (z:=0) (by norm_num)
  rw [xRate,mul_zero,zero_add] at hv
  have hy : ‖Yc i z‖ ≤ 6 := by
    unfold Yc
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul hw hz (norm_nonneg _) (by norm_num)) hv).trans (by norm_num)
  refine ⟨hx,hy,?_⟩
  have hh : |widthRate i/span i phase| ≤ 3 := by
    have hp : 0.5 < span i phase := by unfold span;linarith only [pin_ok i]
    have hs : 0 < span i phase := by linarith only [hp]
    rw [abs_div,abs_of_pos hs,div_le_iff₀ hs]
    linarith only [hp,hw]
  unfold Qc
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs,norm_div,norm_mul,Complex.norm_ofNat]
  linarith only [hh,mul_le_mul hx hy (norm_nonneg _) (by norm_num)]

theorem circle_costs (i : Fin 12) (t : ℝ) :
    ‖Pc i (jouk (circle56 t))‖ ≤ 1e28 ∧ ‖Dc i (jouk (circle56 t))‖ ≤ 1e28 := by
  let z := jouk (circle56 t)
  have hz : ‖z‖ ≤ 3.1 := circle_radius t
  obtain ⟨hu,hi,hv⟩ := complex_disc i hz
  obtain ⟨hx,hy,hq⟩ := physical_circle i hz
  have hj : ‖Moving.Matrix.jac (left i) (right i) z‖ ≤ 1e4 :=
    (Moving.Matrix.jac_bound (lengths i).1 (lengths i).2 t).le
  have he : ‖Uc i z - Xc i z‖ ≤ 117 :=
    (norm_sub_le _ _).trans ((add_le_add hu hx).trans (by norm_num))
  have hf : ‖Vc i z - Yc i z‖ ≤ 9 :=
    (norm_sub_le _ _).trans ((add_le_add hv hy).trans (by norm_num))
  have he₂ := pow_le_pow_left₀ (norm_nonneg _) he 2
  have hk : ‖((0.04:ℝ):ℂ)‖ ≤ 0.04 := by norm_num
  constructor
  · rw [Pc,norm_mul]
    apply le_trans (b:=1e4*(0.04*117^2+4.8e20))
    · refine mul_le_mul hj ((norm_add_le _ _).trans (add_le_add ?_ (cost_bound hu hi)))
        (norm_nonneg _) (by norm_num)
      rw [norm_mul,norm_pow]
      exact mul_le_mul hk he₂ (sq_nonneg _) (by norm_num)
    norm_num
  rw [Dc,norm_mul]
  apply le_trans (b:=1e4*(0.04*(25*117^2+2*117*9)+(25*4.8e20+3*5e20)))
  · refine mul_le_mul hj ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) (by norm_num)
    · rw [norm_mul]
      refine mul_le_mul hk ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) (by norm_num)
      · rw [norm_mul,norm_pow]
        exact mul_le_mul hq he₂ (sq_nonneg _) (by norm_num)
      rw [norm_mul,norm_mul,Complex.norm_ofNat]
      exact mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hf (norm_nonneg _) (by norm_num)
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul hq (cost_bound hu hi) (norm_nonneg _) (by norm_num))
      (mul_le_mul hv (rate_bound hu hi) (norm_nonneg _) (by norm_num))
  norm_num

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmSourceTotals.lean
section
/-! The actual price and rate differ from the sums over the 576 source
nodes by at most 4e-42 each. The receiver in both sums is still the true
fitted receiver. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

open Phase.Ellipse Phase.Ellipse.Motion

def sourceSum (f : Fin 12 → ℝ → ℝ) :=
  ∑ i : Fin 12, ∑ j : Fin 48, V13.FixedPath.ruleCoeff j * f i (V13.FixedPath.ruleNode j)
def sourceCost := sourceSum costCell
def sourceRate := sourceSum rateCell

theorem summed_error {F : Fin 12 → ℂ → ℂ} {f : Fin 12 → ℝ → ℝ}
    (hd : ∀ i, Differentiable ℂ (F i))
    (hb : ∀ i t, ‖F i (jouk (circle56 t))‖ ≤ 1e28)
    (he : ∀ i x, F i (x:ℝ) = (f i x:ℂ)) :
    |sourceSum f - ∑ i, ∫ z in (-1:ℝ)..1, f i z| ≤ 4e-42 := by
  have hs (i : Fin 12) : |discrepancy V13.FixedPath.ruleNode V13.FixedPath.ruleCoeff (f i)| ≤
      3e-43 := by
    have h := error56 ((hd i).differentiableOn) (hb i) (by norm_num)
    have hk := h.1.trans_lt h.2
    simp only [he,Complex.ofReal_re] at hk
    exact hk.le.trans (by norm_num)
  rw [sourceSum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hs i)).trans ?_
  norm_num

theorem cost_nodes : |sourceCost - price12 classical phase| ≤ 4e-42 := by
  rw [price_literal]
  exact summed_error Pc_diff (fun i t => (circle_costs i t).1) Pc_real

theorem rate_nodes (hd : DifferentiableAt ℝ (price12 classical) phase) :
    |sourceRate - deriv (price12 classical) phase| ≤ 4e-42 := by
  rw [rate_literal hd]
  exact summed_error Dc_diff (fun i t => (circle_costs i t).2) Dc_real

theorem cost_needed (hc : 0.16692231009554076480961826810 ≤ sourceCost) :
    1.17127e-16 ≤ price12 classical phase - benchmark := by
  linarith only [hc,Reference.Rule.Block.Half.full_scaled.2,(abs_le.mp cost_nodes).2]

theorem rate_needed (hd : DifferentiableAt ℝ (price12 classical) phase)
    (hr : sourceRate ∈ Icc (2.60e-16:ℝ) 2.601999999999e-16) :
    deriv (price12 classical) phase ∈ Icc (0:ℝ) 2.602e-16 := by
  obtain ⟨hh,hl⟩ := abs_le.mp (rate_nodes hd)
  constructor <;> linarith only [hh,hl,hr.1,hr.2]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end

end
section
-- WarmEnvelope.lean
section
/-! A single integrable envelope for the two normal moments. Unlike a
uniform error in y, this bound survives integration of the derivative
over the whole real line. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

def bell (y : ℝ) := V13.Flow.gauss ((1/100)*y)
def majorant (y : ℝ) := (1+|y|)*bell y

theorem gauss_pos (z : ℝ) : 0 < V13.Flow.gauss z := mul_pos norm_pos (Real.exp_pos _)
theorem bell_pos (y : ℝ) : 0 < bell y := gauss_pos _

theorem gauss_envelope (y u : ℝ) (hu : |u| ≤ 47) :
    V13.Flow.gauss (y-u) ≤ 3*bell y := by
  have h1 : ((1/100:ℝ)*y)^2 ≤ 2+(y-u)^2 := by
    have hq := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hq
    linarith only [hq,sq_nonneg (y-2*u),sq_nonneg (y-u)]
  have hh : Real.exp (-((y-u)^2/2)) ≤
      3*Real.exp (-(((1/100:ℝ)*y)^2/2)) := by
    apply le_trans (b:=Real.exp 1*Real.exp (-(((1/100:ℝ)*y)^2/2)))
    · rw [←Real.exp_add,Real.exp_le_exp]
      linarith only [h1]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9]) (Real.exp_pos _).le
  rw [bell,V13.Flow.gauss,V13.Flow.gauss,mul_left_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_left hh norm_pos.le

theorem majorant_bound : Integrable majorant ∧ (∫ y, majorant y) ≤ 40000 := by
  let U := Phase.Ellipse.Motion.ArcEdge.edge
  have hv : Integrable (fun y : ℝ => U ((1/100:ℝ)*y)) :=
    (integrable_comp_mul_left_iff U (by norm_num : (1/100:ℝ) ≠ 0)).mpr
      Phase.Ellipse.Motion.ArcEdge.integral.1
  have hh (y : ℝ) : |majorant y| ≤ 100*U ((1/100:ℝ)*y) := by
    have hs : 1+|y| ≤ 100*(1+|(1/100:ℝ)*y|) := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/100)]
      linarith only []
    have he := mul_le_mul_of_nonneg_left
      (Real.one_le_exp (by positivity : (0:ℝ) ≤ 0.001*((1/100:ℝ)*y)^2))
      (by positivity : (0:ℝ) ≤ 100*(1+|(1/100:ℝ)*y|))
    rw [mul_one] at he
    rw [majorant,abs_of_pos (mul_pos (by positivity) (bell_pos _))]
    exact (mul_le_mul_of_nonneg_right (hs.trans he) (bell_pos _).le).trans_eq
      (by unfold U Phase.Ellipse.Motion.ArcEdge.edge bell;ring)
  have hi : Integrable majorant := by
    apply (hv.const_mul (100:ℝ)).mono' _ (.of_forall fun y => by
      rw [Real.norm_eq_abs];exact hh y)
    apply Continuous.aestronglyMeasurable
    unfold majorant bell V13.Flow.gauss
    fun_prop
  refine ⟨hi,(integral_mono hi (hv.const_mul (100:ℝ))
    (fun y => (le_abs_self _).trans (hh y))).trans ?_⟩
  rw [integral_const_mul,Measure.integral_comp_mul_left U,smul_eq_mul]
  have hu : (∫ u, U u) ≤ 2.01 := Phase.Ellipse.Motion.ArcEdge.integral.2
  norm_num
  linarith only [hu]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmRefit.lean
section
/-! Compare the continuous posterior with the 48-point posterior. The
integrand is centered at the continuous fit, so its true mass is zero.
The estimate is absolute and holds at every real observation. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

open Phase.Ellipse Phase.Ellipse.Motion
def projected (y u : ℝ) := (u-h y)*V13.Flow.gauss (y-u)
def projectedRow (y : ℝ) (i : Fin 12) (z : ℝ) :=
  span i phase * (projected y (ys i z) * dens classical (X i phase z))
def projectedC (y : ℝ) (i : Fin 12) (z : ℂ) :=
  Moving.Matrix.jac (left i) (right i) z * ((Uc i z - (h y:ℂ))*
    V13.FixedPath.complexPhi ((y:ℂ)-Uc i z))

theorem smooth_projected (y : ℝ) (i : Fin 12) :
    Differentiable ℂ (projectedC y i) := by
  apply (Moving.Matrix.jac_diff (left i) (right i)).mul
  apply ((Uc_diff i).sub (differentiable_const _)).mul
  have hs := Uc_diff i
  unfold V13.FixedPath.complexPhi
  fun_prop

theorem projected_bound (y t : ℝ) (i : Fin 12) :
    ‖projectedC y i (jouk (circle56 t))‖ ≤ 3e7*bell y := by
  obtain ⟨hu,hi,_⟩ := complex_disc i (Phase.Ellipse.Motion.circle_radius t)
  have hx := (Complex.abs_re_le_norm _).trans hu
  have hg := (source_test_phi hi y).trans
    (mul_le_mul_of_nonneg_right (gauss_envelope y _ hx) (by norm_num))
  have he : ‖Uc i (jouk (circle56 t)) - (h y:ℂ)‖ ≤ 92 := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hu,h_bound y]
  have hj := (Moving.Matrix.jac_bound (lengths i).1 (lengths i).2 t).le
  rw [projectedC,norm_mul,norm_mul]
  exact (mul_le_mul hj (mul_le_mul he hg (norm_nonneg _) (by norm_num))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)).trans
    (by linarith only [bell_pos y])

theorem projected_real (y : ℝ) (i : Fin 12) (z : ℝ) :
    projectedC y i z = (projectedRow y i z:ℂ) := by
  rw [projectedC,jac_real,(complex_values i z).1,←Complex.ofReal_sub y,
    V13.FixedPath.real_phi,projectedRow,projected]
  push_cast
  ring

theorem projected_zero (y : ℝ) :
    (∑ i : Fin 12, ∫ z in (-1:ℝ)..1, projectedRow y i z) = 0 := by
  obtain ⟨_,hu⟩ := signal_data classical (by norm_num : (0:ℝ)<44) (C phase)
    (fun _ => short phase) 0
  rw [initial] at hu
  have hi (F : ℝ → ℝ) (hc : Continuous F) :
      Integrable (fun x => F (U phase x)) (mu classical 44) :=
    V13.FixedPath.average_integrable hu (F:=fun w => F w.1) (hc.comp continuous_fst)
  have hc : Continuous (fun u => V13.Flow.gauss (y-u)) := by unfold V13.Flow.gauss;fun_prop
  have hm := hi _ hc
  have hz : 0 < ∫ x, V13.Flow.gauss (y-U phase x) ∂mu classical 44 := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => (gauss_pos _).le) hm).mpr
    rw [show Function.support (fun x => V13.Flow.gauss (y-U phase x)) = univ from
      Set.eq_univ_of_forall (fun x => (gauss_pos _).ne')]
    rw [mu,Measure.restrict_apply_univ]
    exact bot_lt_iff_ne_bot.mpr (restricted classical (by norm_num : (0:ℝ)<44))
  have hfit : h y = (∫ x, U phase x * V13.Flow.gauss (y-U phase x) ∂mu classical 44) /
      (∫ x, V13.Flow.gauss (y-U phase x) ∂mu classical 44) := by
    change receiver phase y = _
    rw [←fitted_signal pin_ok,conditional_expectation hu.first]
  have hs := price_law pin_ok (fun _ => projected y)
    (hi (projected y) (by unfold projected; exact (continuous_id.sub continuous_const).mul hc))
  simp only [signal_eq] at hs
  refine hs.symm.trans ?_
  simp only [projected,sub_mul]
  have hv : Integrable (fun x => U phase x * V13.Flow.gauss (y-U phase x)) (mu classical 44) :=
    hi _ (continuous_id.mul hc)
  rw [integral_sub hv (hm.const_mul (h y)),
    integral_const_mul,hfit,div_mul_cancel₀ _ hz.ne',sub_self]

theorem projected_sum (y : ℝ) : |sourceSum (projectedRow y)| ≤ 2e-62*bell y := by
  have hs (i : Fin 12) :
      |discrepancy V13.FixedPath.ruleNode V13.FixedPath.ruleCoeff (projectedRow y i)| ≤
        1e-63*bell y := by
    have hv := error56 (smooth_projected y i).differentiableOn
      (fun t => projected_bound y t i) (mul_pos (by norm_num) (bell_pos y))
    have hk := hv.1.trans_lt hv.2
    simp only [projected_real,Complex.ofReal_re] at hk
    exact hk.le.trans (by linarith only [bell_pos y])
  rw [←sub_zero (sourceSum _),←projected_zero y,sourceSum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hs i)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [bell_pos y]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmPosterior.lean
section
/-! The finite posterior uses 576 source samples and remains uniformly
bounded. The density factor is kept on the receiver difference. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

open Phase.Ellipse.Motion
abbrev Site := Fin 12 × Fin 48

def z (k : Site) := V13.FixedPath.ruleNode k.2
def value (k : Site) := ys k.1 (z k)
def mass (k : Site) :=
  V13.FixedPath.ruleCoeff k.2 * (span k.1 phase * dens classical (X k.1 phase (z k)))
def joint (k : Site) (y : ℝ) := mass k * V13.Flow.gauss (y-value k)
def prob (y : ℝ) := ∑ k, joint k y
def first (y : ℝ) := ∑ k, value k * joint k y
def g (y : ℝ) := first y / prob y

theorem z_size (k : Site) : |z k| ≤ 1 := (nodes k.2).2.le

theorem value_size (k : Site) : |value k| ≤ 45 := signal_bound k.1 (z_size k)

theorem mass_pos (k : Site) : 0 < mass k := by
  have hs : 0 < span k.1 phase := by unfold span;linarith only [pin_ok k.1]
  exact mul_pos (lt_trans (by norm_num) (nodes k.2).1) (mul_pos hs (positive _))

theorem joint_pos (k : Site) (y : ℝ) : 0 < joint k y := mul_pos (mass_pos _) (gauss_pos _)

theorem prob_pos (y : ℝ) : 0 < prob y :=
  Finset.sum_pos (fun k _ => joint_pos k y) Finset.univ_nonempty

theorem g_cont : Continuous g := by
  have hj (k : Site) : Continuous (joint k) := by unfold joint V13.Flow.gauss;fun_prop
  have hp : Continuous prob := continuous_finsetSum _ (fun k _ => hj k)
  have hh : Continuous first :=
    continuous_finsetSum _ (fun k _ => continuous_const.mul (hj k))
  exact hh.div hp (fun y => (prob_pos y).ne')

theorem g_bound (y : ℝ) : |g y| ≤ 45 := by
  rw [g,abs_div,abs_of_pos (prob_pos y),div_le_iff₀ (prob_pos y),prob,Finset.mul_sum,first]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul,abs_of_pos (joint_pos k y)]
  exact mul_le_mul_of_nonneg_right (value_size k) (joint_pos _ _).le

theorem centered (y : ℝ) :
    sourceSum (projectedRow y) = (g y - h y) * prob y := by
  rw [g,sub_mul,div_mul_cancel₀ _ (prob_pos y).ne',first,prob,Finset.mul_sum,
    ←Finset.sum_sub_distrib,Fintype.sum_prod_type]
  unfold sourceSum
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [projectedRow,projected,joint,mass,value,z]
  ring

theorem weighted (y : ℝ) :
    |g y - h y| * prob y ≤ 2e-62*bell y := by
  have hh := projected_sum y
  rwa [centered,abs_mul,abs_of_pos (prob_pos y)] at hh

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmPerturb.lean
section
/-! Integrate the weighted posterior error. One estimate handles both
the price and the phase derivative, over all observations. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

def phaseV (k : Site) := dz k.1 (z k)
def phaseQ (k : Site) := q k.1 (z k)
def factorY (k : Site) (y : ℝ) := phaseQ k + (y-value k)*phaseV k

def chargeY (d : Bool) (k : Site) (a y : ℝ) :=
  if d then factorY k y * (value k-a)^2 + 2*phaseV k*(value k-a) else (value k-a)^2

def observation (d : Bool) (f : ℝ → ℝ) (y : ℝ) :=
  ∑ k, joint k y * chargeY d k (f y) y

theorem phaseV_size (k : Site) : |phaseV k| ≤ 3 :=
  (speed_bound k.1 (z_size k)).trans (by norm_num)

theorem phaseQ_size (k : Site) : |phaseQ k| ≤ 6 := (q_bound k.1 (z_size k)).le

theorem factorY_size (k : Site) (y : ℝ) : |factorY k y| ≤ 150*(1+|y|) := by
  have he : |y-value k| ≤ |y|+45 :=
    (abs_sub _ _).trans (add_le_add le_rfl (value_size k))
  unfold factorY
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact (add_le_add (phaseQ_size k) (mul_le_mul he (phaseV_size k)
    (abs_nonneg _) (by positivity))).trans (by linarith only [abs_nonneg y])

theorem chargeY_size (d : Bool) (k : Site) {a : ℝ} (ha : |a| ≤ 45) (y : ℝ) :
    |chargeY d k a y| ≤ 2e6*(1+|y|) := by
  have he : |value k-a| ≤ 90 :=
    (abs_sub _ _).trans ((add_le_add (value_size k) ha).trans (by norm_num))
  have hsq : |(value k-a)^2| ≤ 90^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) he _
  unfold chargeY
  split
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul (2*phaseV k),abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (add_le_add (mul_le_mul (factorY_size k y) hsq (abs_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left (phaseV_size k) (by norm_num : (0:ℝ) ≤ 2))
        he (abs_nonneg _) (by norm_num))).trans (by linarith only [abs_nonneg y])
  linarith only [hsq,abs_nonneg y]

theorem closeY (d : Bool) (k : Site) (y : ℝ) :
    |chargeY d k (g y) y-chargeY d k (h y) y| ≤
      30000*(1+|y|)*|g y-h y| := by
  let S := g y+h y-2*value k
  have hs : |S| ≤ 180 := by
    rw [abs_le]
    unfold S
    constructor <;> linarith only [(abs_le.mp (g_bound y)).1,(abs_le.mp (g_bound y)).2,
      (abs_le.mp (h_bound y)).1,(abs_le.mp (h_bound y)).2,(abs_le.mp (value_size k)).1,
      (abs_le.mp (value_size k)).2]
  have he : chargeY d k (g y) y-chargeY d k (h y) y =
      (if d then factorY k y*S-2*phaseV k else S)*(g y-h y) := by
    unfold chargeY S
    split <;> ring
  rw [he,abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  split
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (add_le_add (mul_le_mul (factorY_size k y) hs (abs_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (phaseV_size k) (by norm_num : (0:ℝ) ≤ 2))).trans
        (by linarith only [abs_nonneg y])
  linarith only [hs,abs_nonneg y]

theorem row_integrable (d : Bool) (k : Site) {f : ℝ → ℝ}
    (hf : Continuous f) (hb : ∀ y, |f y| ≤ 45) :
    Integrable (fun y => joint k y * chargeY d k (f y) y) := by
  apply (majorant_bound.1.const_mul (mass k*6e6)).mono'
  · apply Continuous.aestronglyMeasurable
    cases d <;> simp only [joint,chargeY,if_true,Bool.false_eq_true,if_false,factorY,V13.Flow.gauss] <;>
      fun_prop
  exact .of_forall fun y => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (joint_pos k y)]
    have hh := mul_le_mul_of_nonneg_left (gauss_envelope y _ ((value_size k).trans (by norm_num)))
      (mass_pos k).le
    exact (mul_le_mul hh (chargeY_size d k (hb y) y) (abs_nonneg _)
      (mul_nonneg (mass_pos k).le (mul_nonneg (by norm_num) (bell_pos _).le))).trans_eq
        (by unfold majorant;ring)

theorem observation_int (d : Bool) {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ y, |f y| ≤ 45) :
    Integrable (observation d f) :=
  integrable_finsetSum _ fun k _ => row_integrable d k hf hb

theorem observation_delta (d : Bool) (y : ℝ) :
    |observation d g y-observation d h y| ≤ 6e-58*majorant y := by
  rw [observation,observation,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have he : (∑ k, joint k y * (30000*(1+|y|)*|g y-h y|)) ≤ 6e-58*majorant y := by
    rw [←Finset.sum_mul,←prob,show prob y*(30000*(1+|y|)*|g y-h y|) =
      30000*(1+|y|)*(|g y-h y| * prob y) by ring]
    exact (mul_le_mul_of_nonneg_left (weighted y) (by positivity)).trans_eq
      (by unfold majorant; ring)
  apply le_trans _ he
  exact Finset.sum_le_sum fun k _ => by
    rw [←mul_sub,abs_mul,abs_of_pos (joint_pos k y)]
    exact mul_le_mul_of_nonneg_left (closeY d k y) (joint_pos _ _).le

theorem refit_cost (d : Bool) :
    |(∫ y, observation d g y) - (∫ y, observation d h y)| ≤ 3e-53 := by
  rw [←integral_sub (observation_int d g_cont g_bound) (observation_int d h_cont h_bound),
    ←Real.norm_eq_abs]
  have hi : ‖∫ y, observation d g y - observation d h y‖ ≤ ∫ y, 6e-58*majorant y :=
    norm_integral_le_of_norm_le (majorant_bound.1.const_mul (6e-58:ℝ))
      (.of_forall fun y => by rw [Real.norm_eq_abs];exact observation_delta d y)
  rw [integral_const_mul] at hi
  exact hi.trans (by linarith only [majorant_bound.2])

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end
-- WarmMidpoint.lean
section
/-! Transfer both real quantities to a finite mixture. The sum uses
the same positive source-node masses for the two computations. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Arc.Endpoint.Right
open Central Parameters Reference Debit Debit.Moving Debit.Moving.Trial
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
set_option Elab.async false
set_option autoImplicit false

def x0 (k : Site) := X k.1 phase (z k)
def tx (k : Site) := xRate k.1 (z k)
def fee (d : Bool) (k : Site) :=
  if d then 0.04 * (phaseQ k*(value k-x0 k)^2 + 2*(value k-x0 k)*(phaseV k-tx k))
  else 0.04*(value k-x0 k)^2
def totalFee (d : Bool) := ∑ k, mass k * fee d k
def finite (d : Bool) := totalFee d + ∫ y, observation d g y
def sampled (d : Bool) := if d then sourceRate else sourceCost

theorem integrated_row (d : Bool) (k : Site) :
    (∫ y, joint k y * chargeY d k (h y) y) =
      mass k * (if d then changeAt (value k) (phaseV k) (phaseQ k) else costAt (value k)) := by
  cases d
  · simp only [Bool.false_eq_true,if_false,costAt,←integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun y => by simp only [joint,chargeY,Bool.false_eq_true,if_false];ring
  simp only [if_true,changeAt,←integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun y => by simp only [joint,chargeY,if_true,factorY];ring

theorem sampled_eq (d : Bool) : sampled d = totalFee d + ∫ y, observation d h y := by
  unfold observation
  rw [integral_finsetSum _ (fun k _ => row_integrable d k h_cont h_bound),
    totalFee,←Finset.sum_add_distrib,Fintype.sum_prod_type]
  simp only [integrated_row]
  cases d <;> simp only [sampled,if_true,Bool.false_eq_true,if_false,sourceRate,sourceCost,sourceSum] <;>
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  · simp only [costCell,mass,fee,x0,value,z,Bool.false_eq_true,if_false]
    ring
  simp only [rateCell,mass,fee,x0,value,z,phaseV,phaseQ,tx,if_true]
  ring

theorem finite_error (d : Bool) : |finite d-sampled d| ≤ 3e-53 := by
  rw [sampled_eq,finite,add_sub_add_left_eq_sub]
  exact refit_cost d

theorem finite_price : |finite false-price12 classical phase| ≤ 5e-42 := by
  have h := abs_sub_le (finite false) sourceCost (price12 classical phase)
  exact h.trans ((add_le_add (finite_error false) cost_nodes).trans (by norm_num))

theorem finite_deriv (hd : DifferentiableAt ℝ (price12 classical) phase) :
    |finite true-deriv (price12 classical) phase| ≤ 5e-42 := by
  have h := abs_sub_le (finite true) sourceRate (deriv (price12 classical) phase)
  exact h.trans ((add_le_add (finite_error true) (rate_nodes hd)).trans (by norm_num))

theorem evaluated {a b : ℝ}
    (ha : |a - finite false| ≤ 1e-30)
    (hb : |b - finite true| ≤ 1e-30)
    (hp : 0.16692231009554076480961826811 ≤ a)
    (hv : b ∈ Icc (2.600000000001e-16:ℝ) 2.601999999998e-16) :
    0.16692231009554076480961826810 ≤ sourceCost ∧
      sourceRate ∈ Icc (2.60e-16:ℝ) 2.601999999999e-16 := by
  have h₁ : |finite false-sourceCost| ≤ 3e-53 := finite_error false
  have h₂ : |finite true-sourceRate| ≤ 3e-53 := finite_error true
  refine ⟨?_,?_,?_⟩
  · linarith only [hp,(abs_le.mp ha).2,(abs_le.mp h₁).2]
  · linarith only [hv.1,(abs_le.mp hb).2,(abs_le.mp h₂).2]
  linarith only [hv.2,(abs_le.mp hb).1,(abs_le.mp h₂).1]

end Wits.Gaussian.V14.Outer.Arc.Endpoint.Right

end
end

end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
open Parameters Reference Outer.Debit Outer.Debit.Moving.Trial Outer.Arc.Endpoint.Right
open Reference.Rule.Block.Half
set_option maxHeartbeats 19000000
set_option maxRecDepth 52000
set_option Elab.async false
set_option autoImplicit false

def end12 (d : Bool) := Outer.Arc.Endpoint.Right.finite d

theorem end12_price : |end12 false-arcCost phase| ≤ 5e-42 := finite_price

theorem end12_rate (hd : DifferentiableAt ℝ arcCost phase) :
    |end12 true-deriv arcCost phase| ≤ 5e-42 := finite_deriv hd

theorem end12_strict {a b : ℝ} (hd : DifferentiableAt ℝ arcCost phase)
    (h₁ : |a-end12 false| ≤ 1e-24) (h₂ : |b-end12 true| ≤ 1e-24)
    (hp : 0.166922310095540764809620 ≤ a) (hv : b ∈ Icc (2.600001e-16:ℝ) 2.601999e-16) :
    1.17127e-16 < arcCost phase-benchmark ∧
      deriv arcCost phase ∈ Ioo (2.60e-16:ℝ) 2.602e-16 := by
  obtain ⟨h₃,h₄⟩ := abs_le.mp (end12_rate hd)
  refine ⟨?_,?_,?_⟩
  · linarith only [hp,(abs_le.mp h₁).2,(abs_le.mp end12_price).2,full_scaled.2]
  · linarith only [hv.1,(abs_le.mp h₂).2,h₄]
  · linarith only [hv.2,(abs_le.mp h₂).1,h₃]

theorem arc_from_end12
    (first : ∀ t ∈ Icc (0:ℝ) phase, PhasePrices.Test arcCost t 1.7e-8)
    (next : ∀ t ∈ Icc phase (phase+0.070), PhasePrices.Test arcCost t 2.8e-8)
    (s : ∀ t ∈ Icc (0:ℝ) phase, full12 t 1e-12 1e-11)
    (r : ∀ t ∈ Icc phase (phase+0.070), full12 t 3e-12 3e-12)
    {a b : ℝ} (h₁ : |a-end12 false| ≤ 1e-24) (h₂ : |b-end12 true| ≤ 1e-24)
    (hp : 0.166922310095540764809620 ≤ a) (hv : b ∈ Icc (2.600001e-16:ℝ) 2.601999e-16) :
    ArcData := by
  have hd := (first phase ⟨by norm_num [phase],le_rfl⟩).1
  have h := end12_strict hd h₁ h₂ hp hv
  exact ⟨first,next,h.1,h.2,full_to_arc s r⟩
end Wits.Gaussian.V14.InnerPaper.Near.TrialGrid
end
