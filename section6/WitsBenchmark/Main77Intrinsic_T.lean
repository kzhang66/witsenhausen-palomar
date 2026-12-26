/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP118Traces
public import WitsBenchmark.V14BridgeMatrixOrder
public import WitsBenchmark.PracCurved

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Trace Dual

set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T h : ℝ → ℝ} {a b x g : ℝ}

/-- Witnesses arbitrarily close to the cut give a non-strict inequality
for the one-sided limits. Strictness requires a separate margin. -/
theorem height_of_witnesses (hl : SideLimits p S x a b)
    (hj : ∀ V, V =ᵐ[p.source] S → EssentialJump V x g) : g ≤ b-a := by
  obtain ⟨V,hV,hl,hr⟩ := hl
  apply le_of_not_gt
  intro h
  let ε := (g-(b-a))/2
  have hp : 0 < ε := half_pos (sub_pos.mpr h)
  obtain ⟨l,hlx,hleft⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hl (Ioi_mem_nhds (sub_lt_self a hp)))
  obtain ⟨r,hxr,hright⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hr (Iio_mem_nhds (lt_add_of_pos_right b hp)))
  obtain ⟨u,hu,v,hv,hh⟩ := (hj V hV).2 l r hlx hxr
  have hu' : a-ε < V u := hleft hu
  have hv' : V v < b+ε := hright hv
  dsimp only [ε] at hu' hv'
  linarith only [hu',hv',hh]



end Wits.Gaussian.V14.Staircase.Central77
