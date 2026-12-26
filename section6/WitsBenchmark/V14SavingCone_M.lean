/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14SavingRows

@[expose] public section

/-! ### V14SavingCone -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

def cone (c s : ℝ) := (max 0 (Real.sqrt c-0.2*s))^2

theorem cone_order (h : a ≤ b) (s : ℝ) : cone a s ≤ cone b s :=
  pow_le_pow_left₀ (le_max_left _ _) (max_le_max_left _ (sub_le_sub (Real.sqrt_le_sqrt h) (le_refl _))) _

theorem cone_delta (ha : 0 ≤ a) (hab : a ≤ b) (hs : 0 ≤ s) :
    cone b s - cone a s ≤ b-a := by
  have hb := ha.trans hab
  have ht := Real.sqrt_le_sqrt hab
  have hv := Real.sq_sqrt ha
  have hw := Real.sq_sqrt hb
  unfold cone
  rcases le_total (Real.sqrt a) (0.2*s) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h)]
    rcases le_total (Real.sqrt b) (0.2*s) with g|g
    · rw [max_eq_left (sub_nonpos.mpr g)]
      linarith
    rw [max_eq_right (sub_nonneg.mpr g)]
    have hx := pow_le_pow_left₀ (sub_nonneg.mpr g)
      (sub_le_sub_left h (Real.sqrt b)) 2
    linarith only [hv,hw,hx,mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr ht)]
  rw [max_eq_right (sub_nonneg.mpr h),max_eq_right (sub_nonneg.mpr (h.trans ht))]
  linarith only [hv,hw,mul_nonneg hs (sub_nonneg.mpr ht)]

theorem cone_lip (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    |cone a s-cone b s| ≤ |a-b| := by
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (cone_order h s)),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [cone_delta ha h hs]
  rw [abs_of_nonneg (sub_nonneg.mpr (cone_order h s)),abs_of_nonneg (sub_nonneg.mpr h)]
  exact cone_delta hb h hs

theorem cone_debit (ha : 0 ≤ a) (hs : 0 ≤ s)
    (hx : |x - (a+1/10^9)*500| ≤ 1/10^10) :
    cone ((⌊x⌋:ℝ)/500) s - 1/10^8 ≤ cone a s := by
  have ht := cone_order (show (⌊x⌋:ℝ)/500 ≤ a+1/10^8 by
    linarith only [Int.floor_le x,(abs_le.mp hx).2]) s
  have hm := cone_delta ha (show a ≤ a+1/10^8 by norm_num) hs
  linarith only [ht,hm]

theorem grid_floor {i j : ℤ} (hi : (i:ℝ)/20000=a) (hj : (j:ℝ)=k)
    (hk : 1 ≤ k) (hk' : k ≤ 500)
    (hx : |x-(a+1/10^9)*k| ≤ 1/10^10) :
    ⌊x⌋ = ⌊a*k⌋ := by
  have h := Int.lt_floor_add_one (a*k)
  have hu : i*j < (⌊a*k⌋+1)*20000 := by
    have h₁ : (i:ℝ)*j < ((⌊a*k⌋:ℝ)+1)*20000 := by
      rw [hj]
      linarith only [h,congrArg (fun y => y*k) hi]
    exact_mod_cast h₁
  have hv : (i:ℝ)*j+1 ≤ ((⌊a*k⌋:ℝ)+1)*20000 := by
    exact_mod_cast (show i*j+1 ≤ (⌊a*k⌋+1)*20000 by omega)
  rw [hj] at hv
  rw [Int.floor_eq_iff]
  obtain ⟨he,hf⟩ := abs_le.mp hx
  constructor
  · linarith only [Int.floor_le (a*k),hk,he]
  · linarith only [hv,hk',hf,congrArg (fun y => y*k) hi]

end Wits.Gaussian.V14.Saving
end
end

/-! ### V14SavingEffort -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

theorem centered_integral (hi : Integrable (fun x => x^2) μ) (u : ℝ) :
    Integrable (fun x => (u-x)^2) μ ∧
    (∫ x, (u-x)^2 ∂μ) = (∫ x, x^2 ∂μ) - 2*u*(∫ x, x ∂μ) + u^2 := by
  have hm : Integrable (fun x => x) μ :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hi).integrable (by norm_num)
  simp_rw [show ∀ x : ℝ, (u-x)^2=(x-u)^2 from fun x => by ring]
  exact second_moment_shift hm hi u

theorem center_shift (hi : Integrable (fun x => x^2) μ) (u r t : ℝ) :
    0.04*(∫ x, (u+t-x)^2 ∂μ) = 0.04*(∫ x, (u-x)^2 ∂μ) +
      0.08*t*(u-r-(∫ x, x-r ∂μ))+0.04*t^2 := by
  have hm : Integrable (fun x => x) μ :=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hi).integrable (by norm_num)
  rw [(centered_integral hi _).2,(centered_integral hi u).2,
    integral_sub hm (integrable_const _),integral_const,probReal_univ,one_smul]
  ring

theorem saving_integral (hi : Integrable (fun x => x^2) μ)
    (hj : Integrable (fun x => Wits.row 0.04 f x (T x)) μ) (u r : ℝ) :
    Integrable (fun x => A f T r u (x-r)) μ ∧
    (∫ x, A f T r u (x-r) ∂μ) = f u+0.04*(∫ x, (u-x)^2 ∂μ) -
      (∫ x, Wits.row 0.04 f x (T x) ∂μ) := by
  have h₁ := (centered_integral hi u).1.const_mul (0.04:ℝ)
  simp only [A,add_sub_cancel,sub_sub_sub_cancel_right]
  have h₂ : Integrable (fun _ => f u) μ := integrable_const _
  refine ⟨(h₂.add h₁).sub hj,?_⟩
  have h₃ : Integrable (fun x => f u+0.04*(u-x)^2) μ := h₂.add h₁
  rw [integral_sub h₃ hj,integral_add h₂ h₁,integral_const_mul,integral_const,
    probReal_univ,one_smul]

theorem cancellation (hi : Integrable (fun x => x^2) μ)
    (hj : Integrable (fun x => Wits.row 0.04 f x (T x)) μ)
    (hc : (∫ x, Wits.row 0.04 f x (T x) ∂μ) ≤
      0.04*(∫ x, (u+t-x)^2 ∂μ)+l*f u+w) (r : ℝ) :
    (1-l)*f u-w-0.08*t*(u-r-(∫ x, x-r ∂μ))-0.04*t^2-
      (∫ x, A f T r u (x-r) ∂μ) ≤ 0 := by
  rw [center_shift hi u r t] at hc
  rw [(saving_integral hi hj u r).2]
  linarith only [hc]

end Wits.Gaussian.V14.Saving
end
end

/-! ### V14SavingFar -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

def far (V D s : ℝ) := V+0.04*(D-s)^2-0.04*max (D+8-s) 0^2

theorem far_spacing (he : 8 ≤ e) (D s : ℝ) :
    max (D+8-s) 0^2 ≤ (D+e-s)^2 := by
  rw [←sq_abs (D+e-s)]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le
    ((show D+8-s ≤ D+e-s by linarith).trans (le_abs_self _)) (abs_nonneg _)) _

theorem beyond (hf : ∀ x, 0 ≤ f x) (he : 8 ≤ e) (r u s : ℝ) :
    0.08*s*e - C f r u e ≤ far (f u) (u-r) s := by
  unfold far C
  linarith only [far_spacing he (u-r) s,hf (u+e)]

theorem far_decreasing (V s : ℝ) : StrictAnti fun D => far V D s := by
  intro a b hab
  simp only [far]
  by_cases h : 0 ≤ a+8-s
  · rw [max_eq_left h, max_eq_left (show 0 ≤ b+8-s by linarith)]
    linarith
  push_neg at h
  rw [max_eq_right h.le]
  by_cases h' : 0 ≤ b+8-s
  · rw [max_eq_left h']
    nlinarith only [h',h,mul_pos (show 0 < s-a-8 by linarith) (show 0 < s-a+8 by linarith)]
  rw [max_eq_right (le_of_not_ge h')]
  nlinarith only [mul_pos (sub_pos.mpr hab) (show 0 < 2*s-a-b by linarith)]

theorem far_grid (hf : ∀ x, 0 ≤ f x) (he : 8 ≤ e) (hd : d ≤ u-r) (hv : f u ≤ V) :
    0.08*s*e - C f r u e ≤ far V d s := by
  refine (beyond hf he r u s).trans ((far_decreasing (f u) s).antitone hd |>.trans ?_)
  unfold far
  linarith only [hv]

theorem beyond_input (hf : ∀ x, 0 ≤ f x) (hd : 0 ≤ u-r) (hu : u-r ≤ 32)
    (hs : 16 ≤ s) : A f T r u s ≤ f u+0.04*s^2 := by
  unfold A Wits.row
  nlinarith only [hf (T (r+s)),sq_nonneg (T (r+s) - (r+s)),mul_nonneg hd
    (show 0 ≤ 2*s-(u-r) by linarith)]

theorem cell_objective (hs : 0 ≤ s) (hb : e ≤ b) (ha : a ≤ C f r u e) :
    0.08*s*e-C f r u e ≤ 0.08*s*b-a :=
  sub_le_sub (mul_le_mul_of_nonneg_left hb (by positivity)) ha

end Wits.Gaussian.V14.Saving
end
end

/-! ### V14SavingLast -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

theorem pair (ht : T ∈ p.canonical) : Trace.pair p T := by
  refine ⟨ht.1,ht.2.1,ht.2.2,?_⟩
  obtain ⟨a,ha,rfl⟩ := p.canonical_stream ht
  rw [(p.in_canonical ha).2]
  exact p.signal_last a

theorem trace_from_min (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ho : Wits.Opt 0.04 (R (p.fit T)) r u) (hr : r < u) (hv : R (p.fit T) u < 0.35) :
    T r = u ∧ ∀ v, Wits.Opt 0.04 (R (p.fit T)) r v → v ≤ u := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hp := Remote.canonical_policy ht
  have h₁ := (pair ht).2.2.2 r
  rw [hk] at h₁
  have hs : 0 ≤ 2*p.σ := by have := p.hs;positivity
  obtain ⟨b,hb,hu,hw,_,_,_,he,_⟩ := trace_advance
    (post_cont _) (post_mono _) hs hp.recv ho hr hv
  have hh := hp.opt b
  rw [hk] at hh
  have hm := wins_every (post_cont _) (post_mono _) hs hp.recv hb hh
  have h₂ := Wits.ordered (by norm_num) (lt_trans hr (sub_pos.mp hw.1)) h₁.1 hh
  have h₃ : b ∈ basin (R (p.fit T)) b := mem_connectedComponentIn hb.1
  have h₄ := isPreconnected_connectedComponentIn.ordConnected.out hu h₃
    (show T r ∈ Icc u b from ⟨h₁.2 u ho,h₂.trans_eq hm⟩)
  have h₅ := (active_inverse (post_cont _) (post_mono _) hs hp.recv h₄ h₁.1).1.symm.trans he
  exact ⟨h₅,fun v h => (h₁.2 v h).trans_eq h₅⟩

theorem trace_after_pass (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ho : Wits.Opt 0.04 (R (p.fit T)) r u) (hd : 1.9 ≤ u-r) (hv : R (p.fit T) u < 0.27) :
    T r = u ∧ deriv (R (p.fit T)) u < 0 := by
  have he := Wits.stationary ho ((actual ht).diff _).hasDerivAt
  exact ⟨(trace_from_min ht hk ho (by linarith) (by linarith)).1,by linarith⟩

end Wits.Gaussian.V14.Saving
end
end

/-! ### V14SavingSquare -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

def linearBill (U g l b t : ℝ) :=
  U*(2*t+t^2/g)+max (1/l-1/b) 0*U^2
def quadraticBill (l b t : ℝ) := l*b*t^2/(l-b)
def bill (U g l b t : ℝ) :=
  if b < l then min (linearBill U g l b t) (quadraticBill l b t)
  else linearBill U g l b t

theorem harm_diff (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    harm a b - harm a l ≤ max (1/l-1/b) 0*a^2 := by
  by_cases h : b ≤ l
  · apply le_trans _ (by positivity : (0:ℝ) ≤ max (1/l-1/b) 0*a^2)
    apply sub_nonpos.mpr
    unfold harm
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h)]
  push_neg at h
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg a))
  have hd : l*b ≤ (a+l)*(a+b) := by nlinarith [mul_pos ha hb, mul_pos ha hl]
  calc
    _ = (b-l)*a^2/((a+l)*(a+b)) := by unfold harm; field_simp; ring
    _ ≤ (b-l)*a^2/(l*b) := div_le_div_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg _)) (by positivity) hd
    _ = _ := by field_simp

theorem linear_bound (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (ht : 0 ≤ t) (hg : 0 < g) (hx : g ≤ x) :
    harm a b*(x+t)^2-harm a l*x^2 ≤ linearBill (a*x) g l b t := by
  have hx' := hg.trans_le hx
  have hh : harm a b ≤ a := by
    unfold harm
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h₁ := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2*x*t+t^2)
  have h₂ := mul_le_mul_of_nonneg_right (harm_diff ha hb hl) (sq_nonneg x)
  have h₃ : a*t^2 ≤ a*x*(t^2/g) := by
    rw [←mul_div_assoc,le_div_iff₀ hg]
    nlinarith only [mul_nonneg (by positivity : 0 ≤ a*t^2) (sub_nonneg.mpr hx)]
  unfold linearBill
  linarith only [h₁,h₂,h₃]

theorem quadratic_remainder (ha : 0 < a) (hb : 0 < b) (h : b < l) (x t : ℝ) :
    quadraticBill l b t - (harm a b*(x+t)^2-harm a l*x^2) =
      (a*(l-b)*x-b*(a+l)*t)^2/((a+b)*(a+l)*(l-b)) := by
  have := hb.trans h
  unfold quadraticBill harm
  field_simp [ne_of_gt (sub_pos.mpr h)]
  ring

theorem bill_bound (ha : 0 < a) (hb : 0 < b) (hl : 0 < l)
    (ht : 0 ≤ t) (hg : 0 < g) (hx : g ≤ x) :
    -bill (a*x) g l b t ≤ harm a l*x^2-harm a b*(x+t)^2 := by
  rw [neg_le,neg_sub]
  have h₁ := linear_bound ha hb hl ht hg hx
  unfold bill
  split_ifs with h
  · refine le_min h₁ (sub_nonneg.mp ?_)
    rw [quadratic_remainder ha hb h]
    exact div_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr h.le))
  exact h₁

theorem bill_sign (ha : 0 ≤ a) (hb : 0 < b) (hl : 0 < l)
    (ht : 0 ≤ t) (hg : 0 < g) : 0 ≤ bill a g l b t := by
  unfold bill linearBill quadraticBill
  split_ifs with h
  · have := sub_pos.mpr h
    positivity
  positivity

end Wits.Gaussian.V14.Saving
end
end
