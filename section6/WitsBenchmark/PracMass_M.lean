/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracBandStats

@[expose] public section

/-! ### PracMass -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Scatter
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}

structure Mix (μ ν σ τ : Measure ℝ) (a m n : ℝ) : Prop where
  mass : 0.034 ≤ a
  pos : 0 ≤ m
  neg : 0 ≤ n
  eq : μ = ENNReal.ofReal a • ν+ENNReal.ofReal m • σ+ENNReal.ofReal n • τ

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
  [IsProbabilityMeasure τ] in
theorem Mix.split (hs : Mix μ ν σ τ a m n) (h1 : Integrable f ν)
    (h2 : Integrable f σ) (h3 : Integrable f τ) :
    (∫ u, f u ∂μ) = a*(∫ u, f u ∂ν)+m*(∫ u, f u ∂σ)+n*(∫ u, f u ∂τ) := by
  have ha := h1.smul_measure (ENNReal.ofReal_ne_top (r := a))
  have hm := h2.smul_measure (ENNReal.ofReal_ne_top (r := m))
  have hn := h3.smul_measure (ENNReal.ofReal_ne_top (r := n))
  rw [hs.eq,integral_add_measure (ha.add_measure hm) hn,integral_add_measure ha hm]
  simp only [integral_smul_measure,ENNReal.toReal_ofReal (by linarith [hs.mass] : 0 ≤ a),
    ENNReal.toReal_ofReal hs.pos,ENNReal.toReal_ofReal hs.neg,smul_eq_mul]

omit [IsProbabilityMeasure μ] in
theorem Mix.normal (hs : Mix μ ν σ τ a m n) (z : ℝ) :
    Z μ z=a*Z ν z+m*Z σ z+n*Z τ z := hs.split (Zint _ z) (Zint _ z) (Zint _ z)

omit [IsProbabilityMeasure μ] in
theorem Mix.first (hs : Mix μ ν σ τ a m n) (z : ℝ) :
    M μ z=a*M ν z+m*M σ z+n*M τ z := hs.split (Mint _ z) (Mint _ z) (Mint _ z)

omit [IsProbabilityMeasure μ] in
theorem Mix.error (hs : Mix μ ν σ τ a m n) (z t : ℝ) :
    loss μ z t=a*loss ν z t+m*loss σ z t+n*loss τ z t :=
  hs.split (loss_int _ z t) (loss_int _ z t) (loss_int _ z t)

omit [IsProbabilityMeasure μ] in
theorem Mix.major (hs : Mix μ ν σ τ a m n) (z : ℝ) :
    a*Z ν z ≤ Z μ z ∧ m*Z σ z ≤ Z μ z ∧ n*Z τ z ≤ Z μ z ∧
    m*loss σ z z ≤ loss μ z z ∧ n*loss τ z z ≤ loss μ z z := by
  have h1 := hs.normal z
  have h2 := hs.error z z
  have ha : 0 ≤ a := by linarith [hs.mass]
  have h3 := mul_nonneg ha (Zpos ν z).le
  have h4 := mul_nonneg hs.pos (Zpos σ z).le
  have h5 := mul_nonneg hs.neg (Zpos τ z).le
  have h6 := mul_nonneg hs.pos (loss_nonneg σ z z)
  have h7 := mul_nonneg hs.neg (loss_nonneg τ z z)
  have h8 := mul_nonneg ha (loss_nonneg ν z z)
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem Band.lower (hs : Band ν w b) (z : ℝ) :
    exp (-((|z|+2*w)^2)/2) ≤ Z ν z := by
  have he : (∫ _ : ℝ, exp (-((|z|+2*w)^2)/2) ∂ν)=exp (-((|z|+2*w)^2)/2) := by
    rw [integral_const,probReal_univ,one_smul]
  rw [← he]
  apply integral_mono_ae (integrable_const _) (Zint ν z)
  filter_upwards [hs.size] with u hu
  apply Real.exp_le_exp.mpr
  have ht := pow_le_pow_left₀ (abs_nonneg (u-z)) (by linarith [abs_sub u z] : |u-z| ≤ |z|+2*w) 2
  rw [sq_abs] at ht
  linarith only [ht]

theorem log_mass : -4 ≤ Real.log 0.034 := by
  rw [Real.le_log_iff_exp_le (by norm_num),Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith [Real.exp_one_gt_d9] : 2.7 ≤ exp 1) 4
  rw [← Real.exp_nat_mul] at he
  norm_num at he
  linarith only [he]

theorem local_loss (hs : Band ν w b) (ha : 0.034 ≤ a) (hn : a*Z ν z ≤ Z μ z) :
    loss μ z z ≤ (|z|+4)^2*Z μ z := by
  have hp : 0.034*exp (-((|z|+2*w)^2)/2) ≤ Z μ z :=
    le_trans (mul_le_mul ha (hs.lower z) (Real.exp_pos _).le (by linarith)) hn
  have hh := Real.log_le_log (by positivity) hp
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hh
  apply (div_le_iff₀ (Zpos μ z)).mp
  refine le_trans (jensen_posterior μ z) ?_
  nlinarith [log_mass,hs.cap,hs.pos,abs_nonneg z]

end Wits.Gaussian.Local.Scatter
end
end

/-! ### V14AdjacentStrip -/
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

open Local.Scatter
structure Strip (μ : Measure ℝ) (w b : ℝ) : Prop where
  pos : 0 < w
  back : 0 ≤ b
  front : b ≤ 2*w
  span : ∀ᵐ u ∂μ, -b ≤ u ∧ u ≤ 2*w-b

omit [IsProbabilityMeasure μ] in
theorem Strip.size (hs : Strip μ w b) : ∀ᵐ u ∂μ, |u| ≤ 2*w := by
  filter_upwards [hs.span] with u hu
  exact abs_le.mpr ⟨by linarith [hu.1,hs.front],by linarith [hu.2,hs.back]⟩

theorem Strip.mean (hs : Strip μ w b) (y : ℝ) :
    -b ≤ post μ y ∧ post μ y ≤ 2*w-b := by
  have h0 := Zpos μ y
  rw [post,le_div_iff₀ h0,div_le_iff₀ h0,Z,Wits.Gaussian.M,← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono_ae ((Zint μ y).const_mul _) (Mint μ y)
    filter_upwards [hs.span] with u hu using mul_le_mul_of_nonneg_right hu.1 (Wpos y u).le
  apply integral_mono_ae (Mint μ y) ((Zint μ y).const_mul _)
  filter_upwards [hs.span] with u hu using mul_le_mul_of_nonneg_right hu.2 (Wpos y u).le

theorem Strip.abs_mean (hs : Strip μ w b) (y : ℝ) : |post μ y| ≤ 2*w :=
  abs_le.mpr ⟨by linarith [(hs.mean y).1,hs.front],by linarith [(hs.mean y).2,hs.back]⟩


theorem Strip.third_int (hs : Strip μ w b) (y : ℝ) : Integrable (fun u => u^3*Wits.Gaussian.W y u) μ := by
  apply (integrable_const ((2*w)^3)).mono' ((continuous_id.pow 3).mul (Wcont y)).aestronglyMeasurable
  filter_upwards [hs.size] with u hu
  erw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (Wpos y u)]
  exact (mul_le_of_le_one_right (by positivity) (Wle y u)).trans
    (pow_le_pow_left₀ (abs_nonneg _) hu 3)

theorem Strip.q_deriv (hs : Strip μ w b) (y : ℝ) :
    HasDerivAt (Q μ) (third μ y-y*Q μ y) y := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t u => u^2*Wits.Gaussian.W t u) (F' := fun t u => u^2*((u-t)*Wits.Gaussian.W t u))
    (bound := fun _ => (2*w)^2) (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1))
    (.of_forall fun t => (Qint μ t).aestronglyMeasurable)
    (Qint μ y) (by apply Continuous.aestronglyMeasurable;unfold Wits.Gaussian.W;fun_prop)
    (by
      filter_upwards [hs.size] with u hu
      intro t _
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Wpos t u),abs_pow]
      exact (mul_le_of_le_one_right (sq_nonneg _) (weighted_abs t u)).trans
        (pow_le_pow_left₀ (abs_nonneg _) hu 2))
    (integrable_const _) (.of_forall fun u t _ => (WD t u).const_mul (u^2))
  have he : (∫ u, u^2*((u-y)*Wits.Gaussian.W y u) ∂μ) = third μ y-y*Q μ y := by
    simp_rw [show ∀ u, u^2*((u-y)*Wits.Gaussian.W y u) = u^3*Wits.Gaussian.W y u-y*(u^2*Wits.Gaussian.W y u) by intro u;ring]
    rw [integral_sub (hs.third_int _) ((Qint μ _).const_mul _),integral_const_mul]
    rfl
  rw [← he]
  exact h.2
end Wits.Gaussian.V14.Adjacent
end
end
