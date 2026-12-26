/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCone_M
public import WitsBenchmark.V14SavingODE

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

variable {G : ℝ → ℝ}
def gain (f G : ℝ → ℝ) (u x : ℝ) :=
  f u+0.04*(u-x)^2-Wits.row 0.04 f x (G x)

theorem derivative (hf : Forced f) (hg : DifferentiableAt ℝ G x)
    (ho : Wits.Opt 0.04 f x (G x)) :
    HasDerivAt (gain f G u) (0.08*(G x-u)) x := by
  have h0 := (hf.diff (G x)).hasDerivAt.comp x hg.hasDerivAt
  have h1 := (((hg.hasDerivAt.sub (hasDerivAt_id' x)).pow 2).const_mul (0.04:ℝ)).add h0
  have h2 := ((((hasDerivAt_id' x).const_sub u).pow 2).const_mul (0.04:ℝ)).const_add (f u)
  have h3 := Wits.stationary ho (hf.diff _).hasDerivAt
  refine HasDerivAt.congr_deriv (h2.sub h1) ?_
  simp only [Nat.add_one_sub_one,Nat.cast_ofNat,pow_one,Pi.sub_apply]
  linear_combination -deriv G x * h3

theorem integral_estimate (hf : Forced f)
    (hg : ∀ x ∈ Icc r b, DifferentiableAt ℝ G x ∧ deriv G x < 0.087)
    (ho : ∀ x ∈ Icc r b, Wits.Opt 0.04 f x (G x))
    (he : G r = u) (hx : x ∈ Icc r b) :
    gain f G u x ≤ 0.04*0.087*(x-r)^2 := by
  let F := fun t => gain f G u t-0.04*0.087*(t-r)^2
  let D := fun t => 0.08*(G t-u)-0.08*0.087*(t-r)
  have hd (t : ℝ) (ht : t ∈ Icc r b) : HasDerivAt F (D t) t := by
    have h1 := derivative (u:=u) hf (hg t ht).1 (ho t ht)
    have h2 := ((((hasDerivAt_id' t).sub_const r).pow 2).const_mul (0.04*0.087:ℝ))
    convert h1.sub h2 using 1
    unfold D
    norm_num
    ring
  have h₀ : F r = 0 := by unfold F gain Wits.row;rw [he];ring
  suffices h : F x ≤ F r by rw [h₀] at h; exact sub_nonpos.mp h
  rcases hx.1.eq_or_lt with h|h
  · rw [h]
  have hsub : Icc r x ⊆ Icc r b := Icc_subset_Icc le_rfl hx.2
  have hc : ContinuousOn F (Icc r x) :=
    fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope F D h hc
    (fun t ht => hd t (hsub (Ioo_subset_Icc_self ht)))
  have hsub' : Icc r z ⊆ Icc r b := Icc_subset_Icc le_rfl (hz.2.le.trans hx.2)
  obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope G (deriv G) hz.1
    (fun t ht => (hg t (hsub' ht)).1.continuousAt.continuousWithinAt)
    (fun t ht => (hg t (hsub' (Ioo_subset_Icc_self ht))).1.hasDerivAt)
  have hl := (hg y (hsub' (Ioo_subset_Icc_self hy))).2
  rw [hy',he,div_lt_iff₀ (sub_pos.mpr hz.1)] at hl
  have hn : D z ≤ 0 := by unfold D;linarith only [hl]
  rw [hz',div_le_iff₀ (sub_pos.mpr h)] at hn
  linarith only [hn]

theorem radius_loss (h : V+0.04*w^2-0.04*0.087*(D+w)^2 ≤ y) :
    V-0.00384*D^2 ≤ y := by
  linarith only [h,sq_nonneg (913*w-87*D),sq_nonneg D]

end Wits.Gaussian.V14.Saving
