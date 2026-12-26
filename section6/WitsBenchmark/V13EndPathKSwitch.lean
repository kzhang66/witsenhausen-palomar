/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKLabels

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {K t W M N : ℝ}
  {μ : Measure (Fin (n+1) × ℝ)} [IsFiniteMeasure μ] {V : Fin (n+1) × ℝ → ℝ}

theorem grid_norm (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (hsplit : μ = joinedMeasure C f t)
    (h : Data μ (signalAt C t) V M)
    (h' : Data μ (fun p => signalAt C t p-p.2) V N) (K : ℝ) :
    Real.sqrt (∫ x, gradient μ Prod.snd (signalAt C t) V K x^2 ∂μ) =
      fieldNorm C f t (Gfield C f K t) := by
  have he : post μ (signalAt C t) V 0 = postAt C f t := by
    funext y
    obtain ⟨hm,hn⟩ := observed_grid hf hp hs hsplit h y
    rw [post,postAt,receiver,hm,hn]
  have hi := gradient_square h h' K
  rw [grid_integral hf hp hs hsplit hi,fieldNorm,pairing]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  apply intervalIntegral.integral_congr
  intro x _
  simp only [gradient,signalAt,he,Gfield,sq]

theorem at_fixed_cut (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) 1 < right (C i) 1) (hsplit : μ = joinedMeasure C f 1)
    (h : Data μ (signalAt C 1) V M)
    (h' : Data μ (fun p => signalAt C 1 p-p.2) V N) (K : ℝ) (hw : 0 ≤ W)
    (he : W^2 = ∫ x, V x^2 ∂μ) :
    -2*W*fieldNorm C f 1 (Gfield C f K 1) ≤
      deriv (paymentCost μ Prod.snd (signalAt C 1) V K) 0 := by
  rw [←grid_norm hf hp hs hsplit h h']
  exact directional_bound h h' K hw he

theorem switch_and_direction {w : Fin n → ℝ} {V₀ η ζ v : ℝ}
    (hj : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ a ∈ Icc (0:ℝ) 1, ∀ i, left (C i) a < right (C i) a)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u)
    (hB : InnerBounds C f K w V₀ η ζ)
    (hv : 0 ≤ v) (hsq : velSq C (switchWeight C f 0) = v^2)
    (hsplit : μ = joinedMeasure C f 1) (h : Data μ (signalAt C 1) V M)
    (h' : Data μ (fun p => signalAt C 1 p-p.2) V N)
    (hw : 0 ≤ W) (he : W^2 = ∫ x, V x^2 ∂μ) :
    0.042*v^2-(13.3*η+1.04*ζ)*v ≤ fitted C f K 1-fitted C f K 0 ∧
    -(5*η+0.043*v)*W ≤ deriv (paymentCost μ Prod.snd (signalAt C 1) V K) 0 := by
  obtain ⟨hsw,hg⟩ := switch_estimates hj hf hp hs hc hB hv hsq
  have hh := at_fixed_cut hf hp (hs 1 (right_mem_Icc.mpr zero_le_one))
    hsplit h h' K hw he
  exact ⟨hsw,le_trans (by linarith only [mul_le_mul_of_nonneg_right hg hw]) hh⟩

end Wits.Gaussian.V13.FixedPath
