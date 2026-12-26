/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14OuterGapTraces
public import WitsBenchmark.V14OuterGapLiftFlow

@[expose] public section

/-! ### V14OuterExcessIdentity -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
variable {p : Parameters} {T h : ℝ → ℝ} {a z x : ℝ}

def extra (p : Parameters) (h : ℝ → ℝ) (a x : ℝ) :=
  row (p.k^2) (R h) x a - minimum (p.k^2) (R h) x

theorem bracket (ht : Remote.Policy p T h) (hk : p.k^2 = 0.04) (_hz : z ≤ x) (a : ℝ) :
    extra p h a x - extra p h a z ∈
      Icc (0.08*(x-z)*(T z-a)) (0.08*(x-z)*(T x-a)) := by
  have h₁ := ht.opt x (T z)
  have h₂ := ht.opt z (T x)
  rw [extra,extra,minimum_achieved (ht.opt x),minimum_achieved (ht.opt z)]
  unfold row at *
  rw [hk] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem bracket_integral (ht : Remote.Policy p T h) (hz : z ≤ x) (a : ℝ) :
    0.08*(∫ b in z..x, T b-a) ∈
      Icc (0.08*(x-z)*(T z-a)) (0.08*(x-z)*(T x-a)) := by
  have hm := mono_choice p.Kpos ht.opt
  have hi : IntervalIntegrable (fun b => T b-a) volume z x :=
    hm.intervalIntegrable.sub intervalIntegrable_const
  have hl : (∫ _ in z..x, T z-a) ≤ ∫ b in z..x, T b-a :=
    intervalIntegral.integral_mono_on hz intervalIntegrable_const hi
      (fun b hb => sub_le_sub_right (hm hb.1) _)
  have hu : (∫ b in z..x, T b-a) ≤ ∫ _ in z..x, T x-a :=
    intervalIntegral.integral_mono_on hz hi intervalIntegrable_const
      (fun b hb => sub_le_sub_right (hm hb.2) _)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl hu
  constructor <;> linarith only [hl,hu]

theorem refinement (ht : Remote.Policy p T h) (hk : p.k^2 = 0.04) (hz : z ≤ x)
    (a : ℝ) (n : ℕ) :
    2^n*|extra p h a x - extra p h a z - 0.08*(∫ b in z..x, T b-a)| ≤
      0.08*(x-z)*(T x-T z) := by
  have hm := mono_choice p.Kpos ht.opt
  induction n generalizing z x with
  | zero =>
    have hh := bracket ht hk hz a
    have hi := bracket_integral ht hz a
    rw [pow_zero,one_mul,abs_le]
    constructor <;> linarith only [hh.1,hh.2,hi.1,hi.2]
  | succ n ih =>
    let m := (z+x)/2
    have hl := ih (show z ≤ m by unfold m;linarith)
    have hu := ih (show m ≤ x by unfold m;linarith)
    have hi (s t : ℝ) : IntervalIntegrable (fun b => T b-a) volume s t :=
      hm.intervalIntegrable.sub intervalIntegrable_const
    rw [←intervalIntegral.integral_add_adjacent_intervals (hi z m) (hi m x),
      mul_add,show extra p h a x - extra p h a z =
        (extra p h a m - extra p h a z)+(extra p h a x - extra p h a m) by ring,
      add_sub_add_comm,pow_succ,mul_right_comm]
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)) (by norm_num)) ?_
    unfold m at *
    linarith only [hl,hu]

theorem extra_integral (ht : Remote.Policy p T h) (hk : p.k^2 = 0.04) (hz : z ≤ x)
    (ha : Opt (p.k^2) (R h) z a) :
    extra p h a x = 0.08*(∫ b in z..x, T b-a) := by
  have he : extra p h a z = 0 := by rw [extra,minimum_achieved (T:=fun _ => a) ha,sub_self]
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨n,hh⟩ := pow_unbounded_of_one_lt
    (0.08*(x-z)*(T x-T z)/|extra p h a x-0.08*(∫ b in z..x, T b-a)|)
    (by norm_num : (1:ℝ) < 2)
  have hi := refinement ht hk hz a n
  rw [he,sub_zero] at hi
  exact not_le_of_gt ((div_lt_iff₀ hp).mp hh) hi
end Debit

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterHalfMass -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Central Parameters
variable {p : Parameters} {c x d r : ℝ} {T f : ℝ → ℝ}

theorem block_floor : (0.000225:ℝ) < Real.exp (-8.375) := by
  have he : 225000000000 < Gap.Lift.e (-16750000) := by decide +kernel
  have hh := (Int.cast_lt (R:=ℝ)).mpr he
  push_cast at hh
  rw [show (-8.375:ℝ) = ((-16750000:ℤ):ℝ)/2000000 by norm_num]
  refine lt_of_lt_of_le ?_ (Gap.Lift.down _)
  unfold Gap.Lift.ex
  linarith only [hh]

theorem density_floor (hp : p.σ = 5) (hx : |x| ≤ 40.9) : 1.6e-16 ≤ dens p x := by
  have ha : 0.066 ≤ (Real.sqrt (2*Real.pi*(5:ℝ)^2))⁻¹ := by
    have hh : Real.sqrt (2*Real.pi*(5:ℝ)^2) ≤ 15 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith only [Real.pi_lt_four]⟩
    rw [←one_div,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 0.066)).trans (by norm_num)
  have hb := pow_le_pow_left₀ (by norm_num) block_floor.le 4
  rw [←Real.exp_nat_mul] at hb
  push_cast at hb
  have he : 4*(-8.375) ≤ -(x^2)/(2*(5:ℝ)^2) := by
    linarith only [pow_le_pow_left₀ (abs_nonneg _) hx 2,sq_abs x]
  unfold dens gaussianPDFReal
  simp only [NNReal.coe_mk,hp,sub_zero]
  exact le_trans (by norm_num : (1.6e-16:ℝ) ≤ 0.066*0.000225^4)
    (mul_le_mul ha (hb.trans (Real.exp_le_exp.mpr he)) (by norm_num) (by positivity))

theorem half_mass (hp : p.σ = 5) (hc : c ∈ Icc (40.34:ℝ) 40.40) :
    8e-17 ≤ p.source.real (Ioc c (c+0.5)) := by
  have ht : c ≤ c+0.5 := by linarith
  have he := integrate_density p (fun _ => 1) ht
  simp only [setIntegral_const,smul_eq_mul,mul_one,one_mul] at he
  rw [he]
  have hh : (∫ x in c..c+0.5, (1.6e-16:ℝ)) ≤ ∫ x in c..c+0.5, dens p x :=
    intervalIntegral.integral_mono_on ht intervalIntegrable_const
      ((continuous_dens hp).intervalIntegrable _ _) (fun x hx => density_floor hp
        (abs_le.mpr ⟨by linarith only [hx.1,hc.1],by linarith only [hx.2,hc.2]⟩))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  linarith only [hh]

theorem discrepancy (hp : p.σ = 5) (hc : c ∈ Icc (40.34:ℝ) 40.40) (hr : c+0.5 ≤ r)
    (hd : 0 ≤ d) (hi : IntegrableOn (fun x => (T x-f x)^2) (Ioc c r) p.source)
    (he : (∫ x in Ioc c r, (T x-f x)^2 ∂p.source) < 8e-17*d^2) :
    ∃ x ∈ Ioc c (c+0.5), |T x-f x| < d := by
  by_contra! hn
  have hs : Ioc c (c+0.5) ⊆ Ioc c r := Ioc_subset_Ioc le_rfl hr
  apply not_le_of_gt he
  refine le_trans (mul_le_mul_of_nonneg_right (half_mass hp hc) (sq_nonneg d)) ?_
  rw [←smul_eq_mul,←setIntegral_const]
  apply le_trans _ (setIntegral_mono_set hi (.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hs))
  refine integral_mono_ae (integrable_const _) (hi.mono_set hs) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact (pow_le_pow_left₀ hd (hn x hx) 2).trans_eq (sq_abs _)
end Debit

end Wits.Gaussian.V14.Outer
end
end
