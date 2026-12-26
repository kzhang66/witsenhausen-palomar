/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.E18Terms

@[expose] public section

/-! Claim E.18: from the node certificates to the interpolation statements `Original`, `Extended` and `WideThirteen` for
the actual costs `arcCost` and `wideCost`. -/
open Set Real Finset Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Interpolation.Extension.Assembly
open Bernstein.Tables
open InnerPaper.Near.TrialGrid (arcCost wideCost)
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ### The derivatives of the two costs -/

theorem arc_deriv {θ : ℝ} (hθ : θ ∈ Icc 0 (pin+0.07)) :
    ∀ᶠ t in 𝓝 θ, HasDerivAt arcCost (arcFamily (arcX t)).continuousForce t := by
  have h₀ : θ ∈ Icc (0:ℝ) (Outer.Debit.phase+0.070) := by
    refine ⟨hθ.1,hθ.2.trans (le_of_eq ?_)⟩
    norm_num [pin,Outer.Debit.phase]
  have h := Outer.Arc.Endpoint.Right.inside_open.mem_nhds (Outer.Arc.Endpoint.Right.arc_interior h₀)
  filter_upwards [h] with t ht
  have h₁ : |arcX t| < 1.05 := ht.2
  rw [←arc_terms (q := Outer.Arc.Endpoint.Right.model) rfl rfl rfl h₁]
  exact Outer.Arc.Endpoint.Right.variation_actual ht

theorem wide_deriv {θ : ℝ} (hθ : |θ-pin| ≤ 0.12) :
    ∀ᶠ t in 𝓝 θ, HasDerivAt wideCost (wideFamily (wideX t)).continuousForce t := by
  have h₀ : |θ-Outer.Debit.phase| ≤ 0.12 := hθ
  have h := Outer.Wide13.Decoder.inside_open.mem_nhds (Outer.Wide13.Decoder.wide_interior h₀)
  filter_upwards [h] with t ht
  have h₁ : |wideX t| < 1.05 := ht.2
  rw [←wide_terms (q := Outer.Wide13.Decoder.model) rfl rfl rfl (h₁.trans (by norm_num))]
  exact Outer.Wide13.Decoder.variation_actual ht

/-! ### The nodes -/





/-! ### The three interpolation statements -/





end Wits.Gaussian.V14.Interpolation.Extension.Assembly
end
