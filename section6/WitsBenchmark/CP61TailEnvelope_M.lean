/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP59TerminalFloor

@[expose] public section

/-! ### CP61TailEnvelope -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters Local.Low
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 16000000
set_option Elab.async false
variable {ν : Measure ℝ} [IsFiniteMeasure ν] {v : ℝ → ℝ} {z s a w M K δ D : ℝ}

/-- An auxiliary Wits.Gaussian.Local.Low.likelihood with unit mass under the noise distribution. -/
theorem tail_likelihood (ν : Measure ℝ) [IsFiniteMeasure ν] (hv : Measurable v) (a : ℝ) :
    Integrable (fun z => ∫ t, Wits.Gaussian.Local.Low.likelihood (v t-a) z ∂ν) noise ∧
    (∫ z, ∫ t, Wits.Gaussian.Local.Low.likelihood (v t-a) z ∂ν ∂noise) = ν.real univ ∧
    ∀ᵐ z ∂noise, Integrable (fun t => Wits.Gaussian.Local.Low.likelihood (v t-a) z) ν := by
  let F := fun e : ℝ × ℝ => Wits.Gaussian.Local.Low.likelihood (v e.1-a) e.2
  have hm : Measurable F := by unfold F Wits.Gaussian.Local.Low.likelihood; fun_prop
  have hl : Integrable F (ν.prod noise) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨.of_forall (fun t => (tilt_total (v t-a)).1),?_⟩
    have he (t z : ℝ) : ‖F (t,z)‖ = Wits.Gaussian.Local.Low.likelihood (v t-a) z :=
      Real.norm_of_nonneg (Real.exp_pos _).le
    simp_rw [he,fun t => (tilt_total (v t-a)).2]
    exact integrable_const _
  refine ⟨hl.integral_prod_right,?_,((integrable_prod_iff' hm.aestronglyMeasurable).mp hl).1⟩
  rw [← integral_integral_swap (f:=fun t z => Wits.Gaussian.Local.Low.likelihood (v t-a) z) hl]
  simp_rw [fun t => (tilt_total (v t-a)).2]
  rw [integral_const,smul_eq_mul,mul_one]

theorem pay_one_shift (hK : 0 < K) (hw : (w-s)^4*Real.exp (a^2-(a-s)*w) ≤ M) (z : ℝ) :
    (w-s)^2 * lik (z+s) w ≤
      (K/2*Wits.Gaussian.Local.Low.likelihood a z)*lik (z+s) w + (M/(2*K))*Wits.Gaussian.Local.Low.likelihood (w-a) z := by
  have ht : (w-s)^4*lik (z+s) w ≤ M*Wits.Gaussian.Local.Low.likelihood (w-a) z*Wits.Gaussian.Local.Low.likelihood a z := by
    have hh := mul_le_mul_of_nonneg_right hw (show 0 ≤ Wits.Gaussian.Local.Low.likelihood (w-a) z*Wits.Gaussian.Local.Low.likelihood a z from
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    unfold Wits.Gaussian.Local.Low.likelihood at hh
    rw [mul_assoc,←Real.exp_add,←Real.exp_add,show
      a^2-(a-s)*w + ((w-a)*z-(w-a)^2/2+(a*z-a^2/2)) = w*(z+s)-w^2/2 by ring] at hh
    unfold Wits.Gaussian.Local.Low.likelihood
    rw [mul_assoc,←Real.exp_add]
    exact hh
  have hs := mul_nonneg (sq_nonneg ((w-s)^2 - K*Wits.Gaussian.Local.Low.likelihood a z)) (show 0 ≤ lik (z+s) w from
    (Real.exp_pos _).le)
  apply le_of_mul_le_mul_left _ (show 0 < 2*K*Wits.Gaussian.Local.Low.likelihood a z from
    mul_pos (by positivity) (Real.exp_pos _))
  rw [mul_add,show 2*K*Wits.Gaussian.Local.Low.likelihood a z*(M/(2*K)*Wits.Gaussian.Local.Low.likelihood (w-a) z) =
    M*Wits.Gaussian.Local.Low.likelihood (w-a) z*Wits.Gaussian.Local.Low.likelihood a z by field_simp]
  linarith only [ht,hs]

/-- The unnormalized contribution is dominated pointwise by a multiple
    of the full posterior denominator. Its integrated coefficient is at most K. -/
theorem tail_envelope (ν : Measure ℝ) [IsFiniteMeasure ν] (hv : Measurable v)
    (hK : 0 < K) (hδ : 0 < δ) (hM : 0 ≤ M)
    (h : M*ν.real univ ≤ K^2*δ)
    (hw : ∀ᵐ t ∂ν, (v t-s)^4*Real.exp (a^2-(a-s)*v t) ≤ M)
    (hi : ∀ z, Integrable (fun t => lik (z+s) (v t)) ν) :
    ∃ b : ℝ → ℝ, Integrable b noise ∧ (∫ z, b z ∂noise) ≤ K ∧
      ∀ᵐ z ∂noise, ∀ D, δ ≤ D → (∫ t, lik (z+s) (v t) ∂ν) ≤ D →
        (∫ t, (v t-s)^2*lik (z+s) (v t) ∂ν) ≤ b z*D := by
  obtain ⟨hi',he,hj⟩ := tail_likelihood ν hv a
  let b := fun z => K/2*Wits.Gaussian.Local.Low.likelihood a z + M/(2*K*δ)*(∫ t, Wits.Gaussian.Local.Low.likelihood (v t-a) z ∂ν)
  have h₁ := (tilt_total a).1.const_mul (K/2)
  have h₂ := hi'.const_mul (M/(2*K*δ))
  refine ⟨b,h₁.add h₂,?_,?_⟩
  · change (∫ z, K/2*Wits.Gaussian.Local.Low.likelihood a z + M/(2*K*δ)*(∫ t, Wits.Gaussian.Local.Low.likelihood (v t-a) z ∂ν) ∂noise) ≤ K
    rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,he,(tilt_total a).2,mul_one]
    rw [div_mul_eq_mul_div,add_comm,←le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    linarith only [h]
  filter_upwards [hj] with z hz
  intro D hd hD
  have hm := (hi z).const_mul (K/2 * Wits.Gaussian.Local.Low.likelihood a z)
  have hn := hz.const_mul (M/(2*K))
  have hh := integral_mono_of_nonneg
    (μ:=ν) (f:=fun t => (v t-s)^2*lik (z+s) (v t))
    (.of_forall fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (hm.add hn) (hw.mono fun t hu => pay_one_shift hK hu z)
  refine hh.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hm hn,integral_const_mul,integral_const_mul]
  unfold b
  rw [add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hD
    (mul_nonneg (by positivity) (Real.exp_pos _).le)) ?_
  have hp : 0 ≤ ∫ t, Wits.Gaussian.Local.Low.likelihood (v t-a) z ∂ν := integral_nonneg fun _ => (Real.exp_pos _).le
  refine le_trans (b:=M/(2*K*δ)*(∫ t, Wits.Gaussian.Local.Low.likelihood (v t-a) z ∂ν)*δ) (le_of_eq ?_) ?_
  · field_simp
  exact mul_le_mul_of_nonneg_left hd (by positivity)

end Wits.Gaussian.V14.Outer.Debit.Late
end
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters Wits.Gaussian.Trace
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 18000000
set_option Elab.async false
variable {p : Parameters} {T h : ℝ → ℝ} {μ z s y r c δ K J u M a A w : ℝ}

def pulseWeight (T : ℝ → ℝ) (μ z t : ℝ) := lik z (T t-μ)
def pulseBill (T : ℝ → ℝ) (μ s z t : ℝ) := (T t-μ-s)^2*pulseWeight T μ z t
def pulseBias (T : ℝ → ℝ) (μ s z t : ℝ) := term μ z (-s) (T t)
def pulseShare (T : ℝ → ℝ) (μ s z y t : ℝ) :=
  2*y*pulseBias T μ s z t-y^2*pulseWeight T μ z t

theorem bill_int (p : Parameters) (ht : Measurable T) (μ s z : ℝ) :
    Integrable (pulseBill T μ s z) p.source := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  have hm := ((Wits.Gaussian.loss_int (p.source.map T) (μ+z) (μ+s)).div_const (W z 0))
  refine ((integrable_map_measure hm.aestronglyMeasurable ht.aemeasurable).mp hm).congr ?_
  filter_upwards with t
  change (T t-(μ+s))^2*W (μ+z) (T t)/W z 0 = _
  rw [pulseBill,pulseWeight,lik,mul_div_assoc,W,W,← Real.exp_sub]
  congr 2 <;> ring

theorem weight_int (p : Parameters) (ht : Measurable T) (μ z : ℝ) :
    Integrable (pulseWeight T μ z) p.source := lik_integrable p ht μ z

theorem bias_int (p : Parameters) (ht : Measurable T) (μ s z : ℝ) :
    Integrable (pulseBias T μ s z) p.source := (term_formula ht μ z (-s)).1

theorem share_int (p : Parameters) (ht : Measurable T) (μ s z y : ℝ) :
    Integrable (pulseShare T μ s z y) p.source :=
  ((bias_int p ht μ s z).const_mul (2*y)).sub ((weight_int p ht μ z).const_mul (y^2))

theorem share_apply (p : Parameters) (ht : Measurable T) (μ s z y : ℝ) (E : Set ℝ) :
    (∫ t in E, pulseShare T μ s z y t ∂p.source) =
      2*y*(∫ t in E, pulseBias T μ s z t ∂p.source) -
        y^2*(∫ t in E, pulseWeight T μ z t ∂p.source) := by
  unfold pulseShare
  rw [integral_sub ((bias_int p ht μ s z).const_mul _).integrableOn
    ((weight_int p ht μ z).const_mul _).integrableOn,integral_const_mul,integral_const_mul]

theorem share_below (p : Parameters) (ht : Measurable T) (μ s z y : ℝ) (E : Set ℝ) :
    (∫ t in E, pulseShare T μ s z y t ∂p.source) ≤
      ∫ t in E, pulseBill T μ s z t ∂p.source := by
  apply integral_mono (share_int p ht μ s z y).integrableOn (bill_int p ht μ s z).integrableOn
  intro t
  rw [pulseShare,pulseBias,pulseBill,pulseWeight,weight_eq]
  linarith only [mul_nonneg (sq_nonneg (T t-μ-s+y)) (show 0 ≤ lik z (T t-μ) from (Real.exp_pos _).le)]

theorem share_exact (ht : Remote.Policy p T h) (hy : y = μ+s-h (μ+z)) :
    (∫ t, pulseShare T μ s z y t ∂p.source) =
      y^2*(∫ t, pulseWeight T μ z t ∂p.source) := by
  have hb : (∫ t, pulseBias T μ s z t ∂p.source) =
      y*(∫ t, pulseWeight T μ z t ∂p.source) := by
    have hb := (term_formula (μ:=p.source) ht.adm.sig μ z (μ-h (μ+z))).2
    rw [←ht.fit,show μ-(μ-h (μ+z))-h (μ+z) = 0 by ring,zero_mul,zero_div] at hb
    have hx (t : ℝ) : term μ z (μ-h (μ+z)) (T t) =
        pulseBias T μ s z t-y*pulseWeight T μ z t := by
      rw [pulseBias,weight_eq,weight_eq,pulseWeight,hy]
      ring
    simp_rw [hx] at hb
    rw [integral_sub (bias_int p ht.adm.sig μ s z) ((weight_int p ht.adm.sig μ z).const_mul _),
      integral_const_mul,sub_eq_zero] at hb
    exact hb
  have he := share_apply p ht.adm.sig μ s z y univ
  simp only [setIntegral_univ,hb] at he
  rw [he]
  ring

theorem share_interior (p : Parameters) (ht : Measurable T) (E : Set ℝ) (y : ℝ)
    (hh : |∫ t in E, pulseBias T μ s z t ∂p.source| ≤
      u*(∫ t in E, pulseWeight T μ z t ∂p.source)) :
    (∫ t in E, pulseShare T μ s z y t ∂p.source) ≤
      u^2*(∫ t in E, pulseWeight T μ z t ∂p.source) := by
  have hd : 0 ≤ ∫ t in E, pulseWeight T μ z t ∂p.source :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  rw [share_apply p ht]
  rcases le_total 0 y with hy|hy
  · linarith only [mul_nonneg (sq_nonneg (y-u)) hd,mul_le_mul_of_nonneg_left (abs_le.mp hh).2 hy]
  linarith only [mul_nonneg (sq_nonneg (y+u)) hd,mul_le_mul_of_nonpos_left (abs_le.mp hh).1 hy]

end Wits.Gaussian.V14.Outer.Debit.Late
end
end

/-! ### CP62Band -/
section
/-! A positive likelihood bound for the shifted competitor. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Debit.Late
open Parameters
set_option autoImplicit false
set_option maxRecDepth 45000
set_option maxHeartbeats 5000000
set_option Elab.async false

def trialOdds (z : ℝ) := 12500*1.165*Real.exp (7.97*(-z-0.15)-7.97^2/2)

def trialBand (z : ℝ) :=
  if z ∈ Icc (-4.5:ℝ) 4.5 then
    if z ≤ -1.5 then 0.2+(8.34-0.2)*(trialOdds z/(1+trialOdds z))
    else 0.157
  else 9

def trialCore (z : ℝ) := 0.2+(8.34-0.2)*(trialOdds z/(1+trialOdds z))

theorem trialOdds_pos (z : ℝ) : 0 < trialOdds z := by unfold trialOdds;positivity

theorem trialCore_cont : Continuous trialCore := by
  have ht : Continuous trialOdds := by unfold trialOdds;fun_prop
  have hp (z : ℝ) : 1+trialOdds z ≠ 0 := by have := trialOdds_pos z;positivity
  exact continuous_const.add
    (continuous_const.mul (ht.div (continuous_const.add ht) hp))

theorem trialCore_box (z : ℝ) : trialCore z ∈ Icc (0:ℝ) 8.34 := by
  have hh := trialOdds_pos z
  have hm : trialOdds z/(1+trialOdds z) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only)
  unfold trialCore
  exact ⟨by linarith only [div_nonneg hh.le (by positivity : 0 ≤ 1+trialOdds z)],by linarith only [hm]⟩

theorem trialBand_box (z : ℝ) : trialBand z ∈ Icc (0:ℝ) 9 := by
  unfold trialBand
  split
  · split
    · exact ⟨(trialCore_box z).1,(trialCore_box z).2.trans (by norm_num)⟩
    norm_num
  norm_num

theorem trialBand_integrable :
    Integrable (fun z => trialBand z ^ 2) (gaussianReal 0 1) := by
  have hm : Measurable trialBand :=
    Measurable.ite measurableSet_Icc (Measurable.ite measurableSet_Iic
      trialCore_cont.measurable measurable_const) measurable_const
  exact (integrable_const (μ:=gaussianReal 0 1) ((9:ℝ)^2)).mono'
    ((hm.pow_const 2).aestronglyMeasurable)
    (.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (trialBand_box z).1 (trialBand_box z).2 2)

end Wits.Gaussian.V14.Outer.Debit.Late

end
end
