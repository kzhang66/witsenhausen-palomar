/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.CP48Prior_T
public import WitsBenchmark.CP48Integrated_T
public import WitsBenchmark.CP48Direct_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.InnerPaper.Near
open Parameters Reference Remote Trace Gain Inward Inward.Reach Inward.Reach.Joint
open Inward.Jumps V13.FixedPath Link MatrixProof Geo.OuterTrial.FineGate PacketEstimate Adjacent.OneSided
open Outer.Debit Outer.Rows.Thirteen SplitTotals
open Phase.Hessian Phase.Hessian.Tight
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 26000
set_option Elab.async false
theorem rows_iff_geometry :
    PriorGeometryAndRows ↔
      ∀ S ∈ classical.canonical, ∃ T ∈ classical.canonical,
        (S =ᵐ[classical.source] T ∨ S =ᵐ[classical.source] flipLaw T) ∧
          ∃ θ c u, Earlier T θ c u ∧ Middle T c := by
  constructor
  · intro h S hs
    obtain ⟨T,ht,hf,θ,c,u,a,m,_⟩ := h S hs
    exact ⟨T,ht,hf,θ,c,u,a,m⟩
  intro h
  refine rows_of_local (fun S hs => ?_)
  obtain ⟨T,ht,hf,θ,c,u,a,m⟩ := h S hs
  exact ⟨T,ht,hf,θ,c,u,exits_checked ht a m⟩


variable (h : Orientations classical)
  (hc : ∀ V ∈ classical.canonical, MainAndOuter (R (classical.fit V)) V)
  (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
  (hj : benchmark - Rule.centralOpt < 4.32112013e-23)
  (hp : PanelPrice)
include h hc he hj hp

theorem physical_prices {T : ℝ → ℝ} {θ : ℝ} (ht : T ∈ classical.canonical)
    (ho : oriented T θ) (d : Comparisons T θ (grid ht θ)) :
    (radius T θ (moves θ (grid ht θ)) ≤ 4.276e-11 → TwoPass.comparisons T row1) ∧
    (radius T θ (moves θ (grid ht θ)) ≤ 3.263e-12 → TwoPass.comparisons T row2) := by
  obtain ⟨a,m⟩ := earlier_middle h hc he hj hp ht ho d
  exact listed_at_entry ht (exits_checked ht a m)

theorem geometry_no_ray_tests
    (d : ∀ T, ∀ ht : T ∈ classical.canonical, ∀ θ, oriented T θ → Comparisons T θ (grid ht θ)) :
    PriorGeometryAndRows :=
  geometry_rows_from_comparisons h hc he hj hp d
    (fun T ht θ ho => physical_prices h hc he hj hp ht ho (d T ht θ ho))



end Wits.Gaussian.V14.InnerPaper.Near
