/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E18Force
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! Claim E.18. The omitted observations. For a remote observation the posterior
is analytic on a disk whose radius decreases like the inverse of the observation.
This gives the size and the phase derivative of the omitted part of the force. -/
open Set Filter Topology MeasureTheory Metric
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem far_exp : Real.exp (-103) ≤ 1e-44 := by
  have h : (1e44:ℝ) ≤ Real.exp 103 := by
    have h' : (2.7182818283:ℝ)^103 ≤ Real.exp 1^103 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
    rw [←Real.exp_nat_mul] at h'
    refine le_trans (by norm_num) (h'.trans_eq (by norm_num))
  rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  exact le_trans (by norm_num) h

theorem far_point {a B : ℝ} (ha : B < a) (h0 : 0 ≤ B) (hB : B ≤ 60) :
    4*(a+46)*(7e6*(a+47)*(0.401*Real.exp (-((a-B+14.4)^2/2)))) ≤ 4e-33*Real.exp (B-a) := by
  obtain ⟨s,rfl⟩ : ∃ s, a = B+s := ⟨a-B,by ring⟩
  have hs : 0 < s := by linarith only [ha]
  have h₁ : (B+s+46)*(B+s+47) ≤ 107^2*Real.exp s := by
    have h₂ : 1+s/107 ≤ Real.exp (s/107) := by linarith only [Real.add_one_le_exp (s/107)]
    have h₃ : (1+s/107)^2 ≤ Real.exp s := by
      refine (pow_le_pow_left₀ (by positivity) h₂ 2).trans ?_
      rw [←Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by push_cast; linarith only [hs])
    nlinarith only [h₃,hs,hB,h0]
  have h₄ : Real.exp (-((B+s-B+14.4)^2/2)) ≤ 1e-44*Real.exp (-(2*s)) := by
    calc _ ≤ Real.exp (-103+-(2*s)) := Real.exp_le_exp.mpr (by nlinarith only [hs])
      _ = Real.exp (-103)*Real.exp (-(2*s)) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right far_exp (Real.exp_pos _).le
  have h₅ : Real.exp s*Real.exp (-(2*s)) = Real.exp (B-(B+s)) := by
    rw [←Real.exp_add]; congr 1; ring
  have h₆ := mul_le_mul h₁ h₄ (Real.exp_pos _).le (by positivity)
  have h₇ := Real.exp_pos (B-(B+s))
  have h₈ : 107^2*Real.exp s*(1e-44*Real.exp (-(2*s))) = 107^2*1e-44*Real.exp (B-(B+s)) := by
    rw [←h₅]; ring
  rw [h₈] at h₆
  generalize Real.exp (-((B+s-B+14.4)^2/2)) = u at h₆ ⊢
  generalize Real.exp (B-(B+s)) = v at h₆ h₇ ⊢
  nlinarith only [h₆,h₇]

def remote (B : ℝ) : Set ℝ := Iio (-B) ∪ Ioi B

theorem remote_mem {B y : ℝ} (h0 : 0 ≤ B) : y ∈ remote B ↔ B < |y| := by
  unfold remote
  rw [lt_abs,mem_union,mem_Iio,mem_Ioi]
  constructor
  · rintro (h|h)
    · exact Or.inr (by linarith)
    exact Or.inl h
  rintro (h|h)
  · exact Or.inr h
  exact Or.inl (by linarith)

theorem remote_measurable (B : ℝ) : MeasurableSet (remote B) :=
  measurableSet_Iio.union measurableSet_Ioi

theorem remote_exp {B : ℝ} (h0 : 0 ≤ B) :
    IntegrableOn (fun y => Real.exp (B-|y|)) (remote B) ∧
      ∫ y in remote B, Real.exp (B-|y|) = 2 := by
  have h₁ : IntegrableOn (fun y => Real.exp (B-|y|)) (Ioi B) ∧
      ∫ y in Ioi B, Real.exp (B-|y|) = 1 := by
    have he : ∀ y ∈ Ioi B, Real.exp B*Real.exp (-y) = Real.exp (B-|y|) := fun y hy => by
      rw [←Real.exp_add,abs_of_pos (lt_of_le_of_lt h0 hy),sub_eq_add_neg]
    have hj : IntegrableOn (fun y => Real.exp B*Real.exp (-y)) (Ioi B) :=
      (integrableOn_exp_neg_Ioi B).const_mul (Real.exp B)
    refine ⟨hj.congr_fun he measurableSet_Ioi,?_⟩
    rw [←setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,integral_exp_neg_Ioi,
      ←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have h₂ : IntegrableOn (fun y => Real.exp (B-|y|)) (Iio (-B)) ∧
      ∫ y in Iio (-B), Real.exp (B-|y|) = 1 := by
    have he : ∀ y ∈ Iio (-B), Real.exp B*Real.exp y = Real.exp (B-|y|) := fun y hy => by
      rw [←Real.exp_add,abs_of_neg (by linarith [mem_Iio.mp hy]),sub_neg_eq_add]
    have hj : IntegrableOn (fun y => Real.exp B*Real.exp y) (Iio (-B)) :=
      ((integrableOn_exp_Iic (-B)).mono_set Iio_subset_Iic_self).const_mul (Real.exp B)
    refine ⟨hj.congr_fun he measurableSet_Iio,?_⟩
    rw [←setIntegral_congr_fun measurableSet_Iio he,integral_const_mul,←integral_Iic_eq_integral_Iio,
      integral_exp_Iic,←Real.exp_add,add_neg_cancel,Real.exp_zero]
  refine ⟨h₂.1.union h₁.1,?_⟩
  rw [remote,setIntegral_union ?_ measurableSet_Ioi h₂.1 h₁.1,h₁.2,h₂.2]
  · norm_num
  exact disjoint_left.mpr fun y hy hy' => by
    rw [mem_Iio] at hy
    rw [mem_Ioi] at hy'
    linarith

namespace Shape
variable {m : ℕ} {S : Shape m} {U : Set ℂ} {B : ℝ}

/-- The force with all observations. -/
def full (S : Shape m) (x : ℂ) : ℂ := S.effort x+∫ y, S.line x y

/-- Real phases with a fixed complex neighborhood, and the observation cutoff. -/
structure Good.Inner (_ : S.Good U B) (I : Set ℝ) : Prop where
  isOpen : IsOpen I
  disk : ∀ x ∈ I, closedBall (x:ℂ) (1/400) ⊆ U
  wide : 56 ≤ B
  edge : ∀ i, ∀ x ∈ U, ∀ z ∈ Icc (-1:ℝ) 1, |(S.signal i x z).re|+14.4 ≤ B

variable {I : Set ℝ}

theorem Good.Inner.mem {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) : (x:ℂ) ∈ U :=
  hi.disk x hx (mem_closedBall_self (by norm_num))

theorem Good.Inner.real_region {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) (y : ℝ) :
    ((x:ℂ),y) ∈ region U B := by
  refine ⟨hi.mem hx,Or.inr ?_⟩
  simp

theorem Good.Inner.disk_region {h : S.Good U B} (hi : h.Inner I) {x y : ℝ} (hx : x ∈ I)
    (hy : B < |y|) {w : ℂ} (hw : w ∈ closedBall (x:ℂ) (1/(4*(|y|+46)))) :
    (w,y) ∈ region U B := by
  have hB := hi.wide
  have hp : 0 < |y|+46 := by linarith only [hB,hy]
  have hr : 1/(4*(|y|+46)) ≤ 1/400 := one_div_le_one_div_of_le (by norm_num)
    (by linarith only [hB,hy])
  refine ⟨hi.disk x hx (closedBall_subset_closedBall hr hw),Or.inr ?_⟩
  have h₁ : |w.im| ≤ 1/(4*(|y|+46)) := by
    have := Complex.abs_im_le_norm (w-x)
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at this
    exact this.trans (mem_closedBall_iff_norm.mp hw)
  simp only
  calc |w.im| * (|y|+46) ≤ 1/(4*(|y|+46))*(|y|+46) := mul_le_mul_of_nonneg_right h₁ hp.le
    _ = 1/4 := by field_simp
    _ < 1/2 := by norm_num

theorem Good.Inner.line_far {h : S.Good U B} (hi : h.Inner I) {x y : ℝ} (hx : x ∈ I)
    (hy : B < |y|) {w : ℂ} (hw : w ∈ closedBall (x:ℂ) (1/(4*(|y|+46)))) :
    ‖S.line w y‖ ≤ 7e6*(|y|+47)*(0.401*Real.exp (-((|y|-B+14.4)^2/2))) := by
  have hr := hi.disk_region hx hy hw
  refine h.line_bound hr fun i z hz => ?_
  rw [bell_norm,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_sub,neg_sq]
  have h₁ : (S.signal i w z).im^2 ≤ 0.03^2 := sq_le_sq.mpr (by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.03)]; exact h.signalIm i w hr.1 z hz)
  have h₂ : |y|-B+14.4 ≤ |y-(S.signal i w z).re| := by
    have := abs_sub_abs_le_abs_sub y (S.signal i w z).re
    linarith only [this,hi.edge i w hr.1 z hz]
  have h₃ : (|y|-B+14.4)^2 ≤ (y-(S.signal i w z).re)^2 := by
    rw [←sq_abs (y-_)]
    exact pow_le_pow_left₀ (by linarith only [hy]) h₂ 2
  have h₄ : Real.exp (-((y-(S.signal i w z).re)^2/2)+(S.signal i w z).im^2/2) ≤
      1.002*Real.exp (-((|y|-B+14.4)^2/2)) := by
    rw [add_comm,Real.exp_add]
    exact mul_le_mul (small_exp (by linarith only [h₁])) (Real.exp_le_exp.mpr (by linarith only [h₃]))
      (Real.exp_pos _).le (by norm_num)
  have h₅ := Real.exp_pos (-((|y|-B+14.4)^2/2))
  refine (mul_le_mul root_upper h₄ (Real.exp_pos _).le (by norm_num)).trans ?_
  linarith only [h₅]

theorem Good.Inner.line_small {h : S.Good U B} (hi : h.Inner I) {x y : ℝ} (hx : x ∈ I)
    (hy : B < |y|) : ‖S.line x y‖ ≤ 4e-33*Real.exp (B-|y|) ∧
      ‖deriv (fun w => S.line w y) x‖ ≤ 4e-33*Real.exp (B-|y|) ∧
      DifferentiableAt ℂ (fun w => S.line w y) x := by
  have hB := hi.wide
  have hp : 0 < |y|+46 := by linarith only [hB,hy]
  have hδ : 0 < 1/(4*(|y|+46)) := by positivity
  have hf := far_point hy h.low h.high
  have hd : DifferentiableOn ℂ (fun w => S.line w y) {w | (w,y) ∈ region U B} := h.line_holo.2 y
  have ho := slice_open (region_open h.isOpen B) y
  have hc := fun w hw => hi.line_far hx hy (w := w) hw
  have hP : 0 ≤ 7e6*(|y|+47)*(0.401*Real.exp (-((|y|-B+14.4)^2/2))) := by positivity
  refine ⟨?_,?_,hd.differentiableAt (ho.mem_nhds (hi.real_region hx y))⟩
  · refine (hc x (mem_closedBall_self hδ.le)).trans (le_trans ?_ hf)
    exact le_mul_of_one_le_left hP (by linarith only [hB,hy])
  rw [←Complex.cderiv_eq_deriv ho hd hδ fun w hw => hi.disk_region hx hy hw]
  refine (Complex.norm_cderiv_le hδ fun w hw => hc w (sphere_subset_closedBall hw)).trans ?_
  rw [div_div_eq_mul_div,div_one,mul_comm]
  exact hf

theorem Good.Inner.line_cont {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) :
    Continuous (S.line x) :=
  h.line_holo.1.comp_continuous (f := fun y : ℝ => ((x:ℂ),y)) (by fun_prop) (hi.real_region hx)

theorem Good.Inner.line_remote {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) :
    IntegrableOn (S.line x) (remote B) := by
  refine ((remote_exp h.low).1.const_mul 4e-33).mono' (hi.line_cont hx).aestronglyMeasurable ?_
  exact (ae_restrict_iff' (remote_measurable B)).mpr (ae_of_all _ fun y hy =>
    (hi.line_small hx ((remote_mem h.low).mp hy)).1)

theorem remote_compl {B : ℝ} (h0 : 0 ≤ B) : (remote B)ᶜ = Icc (-B) B := by
  ext y
  rw [mem_compl_iff,remote_mem h0,not_lt,abs_le,mem_Icc]

theorem Good.Inner.line_integrable {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) :
    Integrable (S.line x) := by
  rw [←integrableOn_univ,←union_compl_self (remote B),remote_compl h.low]
  exact (hi.line_remote hx).union (hi.line_cont hx).continuousOn.integrableOn_Icc

theorem Good.Inner.full_sub {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) :
    S.full x-S.force B x = ∫ y in remote B, S.line x y := by
  have h₁ := integral_add_compl (remote_measurable B) (hi.line_integrable hx)
  rw [remote_compl h.low,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by linarith [h.low])] at h₁
  rw [full,force,←h₁]
  ring

theorem remote_norm {f : ℝ → ℂ} {B c : ℝ} (h0 : 0 ≤ B)
    (hf : ∀ y ∈ remote B, ‖f y‖ ≤ c*Real.exp (B-|y|)) : ‖∫ y in remote B, f y‖ ≤ c*2 := by
  have h := norm_integral_le_of_norm_le ((remote_exp h0).1.const_mul c)
    ((ae_restrict_iff' (remote_measurable B)).mpr (ae_of_all _ hf))
  rwa [integral_const_mul,(remote_exp h0).2] at h

/-- Size and phase derivative of the omitted observations. -/
theorem Good.Inner.omitted {h : S.Good U B} (hi : h.Inner I) {x : ℝ} (hx : x ∈ I) :
    ‖S.full x-S.force B x‖ ≤ 1e-32 ∧
      ∃ e : ℂ, ‖e‖ ≤ 1e-32 ∧ HasDerivAt (fun t : ℝ => S.full t-S.force B t) e x := by
  have hs {t : ℝ} (ht : t ∈ I) (y) (hy : y ∈ remote B) :=
    hi.line_small ht ((remote_mem h.low).mp hy)
  constructor
  · rw [hi.full_sub hx]
    exact (remote_norm h.low fun y hy => (hs hx y hy).1).trans (by norm_num)
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hi.isOpen x hx
  refine ⟨∫ y in remote B, deriv (fun w => S.line w y) x,
    (remote_norm h.low fun y hy => (hs hx y hy).2.1).trans (by norm_num),?_⟩
  have hm : AEStronglyMeasurable (fun y => deriv (fun w => S.line w y) (x:ℂ))
      (volume.restrict (remote B)) := by
    let t : ℕ → ℝ := fun n => ε/2/((n:ℝ)+1)
    have ht0 (n) : 0 < t n := by simp only [t]; positivity
    have hts (n) : x+t n ∈ I := by
      apply hb
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,Real.norm_eq_abs,abs_of_pos (ht0 n)]
      exact (div_le_self (by positivity) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])).trans_lt
        (by linarith)
    have hlim : Tendsto t atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => (ht0 n).ne'⟩
      exact tendsto_const_div_atTop_nhds_zero_nat (ε/2) |>.comp (tendsto_add_atTop_nat 1) |>.congr
        fun n => by simp [t]
    have hq (n : ℕ) : AEStronglyMeasurable (fun y => ((t n:ℝ):ℂ)⁻¹ *
        (S.line ((x+t n:ℝ):ℂ) y-S.line x y)) (volume.restrict (remote B)) :=
      ((continuous_const).mul ((hi.line_cont (hts n)).sub (hi.line_cont hx))).aestronglyMeasurable
    refine aestronglyMeasurable_of_tendsto_ae atTop hq ?_
    refine (ae_restrict_iff' (remote_measurable B)).mpr (ae_of_all _ fun y hy => ?_)
    have hd := ((hs hx y hy).2.2).hasDerivAt.comp_ofReal
    have h₁ := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hlim
    refine h₁.congr fun n => ?_
    simp only [Function.comp_apply,Complex.real_smul,Complex.ofReal_inv]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (t : ℝ) y => S.line t y) (F' := fun (t : ℝ) y => deriv (fun w => S.line w y) (t:ℂ))
    (μ := volume.restrict (remote B)) (x₀ := x) (bound := fun y => 4e-33*Real.exp (B-|y|)) (Metric.ball_mem_nhds _ hε)
    (eventually_of_mem (hi.isOpen.mem_nhds hx) fun t ht => (hi.line_cont ht).aestronglyMeasurable)
    (hi.line_remote hx) hm
    ((ae_restrict_iff' (remote_measurable B)).mpr (ae_of_all _ fun y hy t ht =>
      (hs (hb ht) y hy).2.1))
    ((remote_exp h.low).1.const_mul _)
    ((ae_restrict_iff' (remote_measurable B)).mpr (ae_of_all _ fun y hy t ht =>
      ((hs (hb ht) y hy).2.2).hasDerivAt.comp_ofReal))
  refine hd.2.congr_of_eventuallyEq ?_
  exact eventually_of_mem (hi.isOpen.mem_nhds hx) fun t ht => hi.full_sub ht

end Shape
end Wits.Gaussian.V14.Interpolation.Extension
