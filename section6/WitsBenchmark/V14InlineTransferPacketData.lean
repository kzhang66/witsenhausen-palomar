/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferPosterior_M
public import WitsBenchmark.V14InlineTransferPacket

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {V W : Ω → ℝ} {z l u e m s n d H a k : ℝ}

structure PacketData (ν : Measure Ω) (V W : Ω → ℝ) (l u e : ℝ) : Prop where
  v : Measurable V
  w : Measurable W
  range : ∀ᵐ x ∂ν, V x ∈ Icc l u ∧ W x ∈ Icc l u
  err : sqrt (∫ x, (V x-W x)^2 ∂ν) ≤ e

theorem compose_sq {f : ℝ → ℝ} (hc : Continuous f) (hv : Measurable V)
    (hr : ∀ᵐ x ∂ν, V x ∈ Icc l u) : MemLp (fun x => f (V x)) 2 ν := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=l) (b:=u)).exists_bound_of_continuousOn hc.continuousOn
  apply (memLp_const C).mono (hc.measurable.comp hv).aestronglyMeasurable
  filter_upwards [hr] with x hx
  exact (hC _ hx).trans (le_abs_self _)

theorem PacketData.moments (h : PacketData ν V W l u e) :
    MemLp V 2 ν ∧ MemLp W 2 ν := by
  refine ⟨compose_sq (l:=l) (u:=u) continuous_id h.v ?_, compose_sq (l:=l) (u:=u) continuous_id h.w ?_⟩
  · exact h.range.mono (fun _ hx => hx.1)
  exact h.range.mono (fun _ hx => hx.2)

def posterior (ν : Measure Ω) (V : Ω → ℝ) (α y : ℝ) :=
  (∫ x, (α+V x)*Gaussian.W y (α+V x) ∂ν) /
    (∫ x, Gaussian.W y (α+V x) ∂ν)

def tiltPrice (z m s n d H e : ℝ) :=
  (n+e*d+H/2*e^2) * exp (z*(e-m)+(s+e)^2/2)

theorem posterior_bound (hp : PacketData ν V W l u e)
    (hm : m ≤ ∫ x, W x ∂ν) (hs : sqrt (∫ x, W x^2 ∂ν) ≤ s)
    (hn : (∫ x, N z (W x) ∂ν) ≤ n) (hd : sqrt (∫ x, N₁ z (W x)^2 ∂ν) ≤ d)
    (hh : ∀ w ∈ Icc l u, |N₂ z w| ≤ H)
    (hz : 0 ≤ z) (hn₀ : 0 ≤ n) (hH : 0 ≤ H) (ha : a+z = k) :
    posterior ν V a k ≤ a + tiltPrice z m s n d H e := by
  have hr : ∀ᵐ x ∂ν, V x ∈ Icc l u := hp.range.mono (fun _ hx => hx.1)
  have ht : ∀ᵐ x ∂ν, W x ∈ Icc l u := hp.range.mono (fun _ hx => hx.2)
  have hi : Integrable (fun x => A z (V x)) ν :=
    (compose_sq (f:=A z) (by unfold A;fun_prop) hp.v hr).integrable (by norm_num)
  have hj : Integrable (fun x => N z (V x)) ν :=
    (compose_sq (f:=N z) (by unfold N A;fun_prop) hp.v hr).integrable (by norm_num)
  have hk : Integrable (fun x => N z (W x)) ν :=
    (compose_sq (f:=N z) (by unfold N A;fun_prop) hp.w ht).integrable (by norm_num)
  have hw : MemLp (fun x => N₁ z (W x)) 2 ν :=
    compose_sq (f:=N₁ z) (by unfold N₁ A;fun_prop) hp.w ht
  have hV := hp.moments.1
  have hW := hp.moments.2
  have he := (Real.sqrt_nonneg _).trans hp.err
  have hd₀ := (Real.sqrt_nonneg _).trans hd
  have hl : exp (-(z*(e-m)+(s+e)^2/2)) ≤ ∫ x, A z (V x) ∂ν := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (avg_A hV hW hp.err hz hi)
    linarith only [mul_le_mul_of_nonneg_left hm hz,
      pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) he) (add_le_add hs le_rfl) 2]
  have h₀ := (exp_pos _).trans_le hl
  unfold posterior
  rw [← ha,ratio_eq ν V z a hi hj h₀,tiltPrice]
  apply add_le_add le_rfl
  have hu : (∫ x, N z (V x) ∂ν) ≤ n+e*d+H/2*e^2 :=
    (avg_N hV hW hp.err hj hk hw hh hH hp.range).trans
      (add_le_add (add_le_add hn (mul_le_mul_of_nonneg_left hd he)) le_rfl)
  apply le_trans (div_le_div_of_nonneg_right hu h₀.le)
  rw [← inv_inv (exp _),← div_eq_mul_inv,← exp_neg]
  exact div_le_div_of_nonneg_left (by positivity) (exp_pos _) hl

end Wits.Gaussian.V14.InlineTransfer
