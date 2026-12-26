/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowWeight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

structure InnerBounds (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (K : ℝ)
    (w : Fin n → ℝ) (V₀ η ζ : ℝ) : Prop where
  v0 : 0 ≤ V₀
  eta : 0 ≤ η
  zeta : 0 ≤ ζ
  size : velSq C w = V₀^2
  density : ∀ θ ∈ Icc (0:ℝ) 1, ∀ k : Fin n, (C k.succ).vl ≠ 0 →
    0.99*w k ≤ switchWeight C f θ k ∧ switchWeight C f θ k ≤ 1.01*w k
  residual : (∑ k : Fin n, if (C k.succ).vl = 0 then (0:ℝ) else
    switchWeight C f 0 k*jump C f K 0 k^2) ≤ ζ^2
  ordinary : ∀ θ ∈ Icc (0:ℝ) 1, fieldNorm C f θ (Gfield C f K 0) ≤ 2.5*η
  signals : ∀ θ ∈ Icc (0:ℝ) 1, fieldNorm C f θ (fieldQ C) ≤ 2.6*V₀
  response : ∀ a ∈ Icc (0:ℝ) 1, fieldNorm C f 1 (gfield C f K a) ≤ 0.021*V₀
  matrix : ∀ θ ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) θ, 0.043*V₀^2 ≤ gram C f K θ a

variable {w : Fin n → ℝ} {V₀ η ζ K : ℝ}

theorem inner_rates (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ a ∈ Icc (0:ℝ) 1, ∀ i, left (C i) a < right (C i) a)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u)
    (hB : InnerBounds C f K w V₀ η ζ) :
    0.043*V₀^2-(13*η+1.02*ζ)*V₀ ≤ fitted C f K 1-fitted C f K 0 ∧
    fieldNorm C f 1 (Gfield C f K 1) ≤ 2.5*η+0.021*V₀ := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  refine ⟨gram_lift h hf hp hs hc K hB.matrix ?_,terminal_norm h hf hp hs hc K
    (hB.ordinary 1 (right_mem_Icc.mpr zero_le_one)) hB.response⟩
  intro θ hθ
  have hz := weight_bound C hp K θ w hB.v0 hB.zeta hB.size
    (fun k hk => (hB.density 0 h₀ k hk).1)
    (fun k hk => (hB.density θ hθ k hk).2) hB.residual
  convert initial_bound hf hp (hs θ hθ) (hs 0 h₀) K (hB.ordinary θ hθ)
    (hB.signals θ hθ) hz using 1
  ring

theorem move_norm (hB : InnerBounds C f K w V₀ η ζ) :
    0.99*V₀^2 ≤ velSq C (switchWeight C f 0) ∧
    velSq C (switchWeight C f 0) ≤ 1.01*V₀^2 := by
  have h₀ := hB.density 0 (left_mem_Icc.mpr zero_le_one)
  rw [←hB.size]
  constructor
  · rw [velSq,velSq,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases he : (C k.succ).vl = 0
    · simp [he]
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (h₀ k he).1 (sq_nonneg _)
  · exact vel_compare C (fun k hk => (h₀ k hk).2)

theorem switch_estimates (h : Joined C) (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ a ∈ Icc (0:ℝ) 1, ∀ i, left (C i) a < right (C i) a)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u)
    (hB : InnerBounds C f K w V₀ η ζ) {V : ℝ}
    (hv : 0 ≤ V) (hsq : velSq C (switchWeight C f 0) = V^2) :
    0.042*V^2-(13.3*η+1.04*ζ)*V ≤ fitted C f K 1-fitted C f K 0 ∧
    2*fieldNorm C f 1 (Gfield C f K 1) ≤ 5*η+0.043*V := by
  obtain ⟨h₁,h₂⟩ := inner_rates h hf hp hs hc hB
  obtain ⟨h₃,h₄⟩ := move_norm hB
  rw [hsq] at h₃ h₄
  have ha : V₀ ≤ 1.01*V :=
    le_of_sq_le_sq (by linarith only [h₃,sq_nonneg V]) (by positivity)
  constructor
  · linarith only [h₁,h₄,sq_nonneg V₀,mul_le_mul_of_nonneg_left ha hB.eta,
      mul_le_mul_of_nonneg_left ha hB.zeta,mul_nonneg hB.eta hv,mul_nonneg hB.zeta hv]
  · linarith only [h₂,ha,hv]

end Wits.Gaussian.V13.Flow
