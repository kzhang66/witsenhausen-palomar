/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Main79Location
public import WitsBenchmark.Main77Central
public import WitsBenchmark.Main77Intrinsic_T
public import WitsBenchmark.Main80Spans

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate Geo
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T h : ℝ → ℝ}

/-- The input for the two orientations of the continuation argument. -/
theorem canonical_both (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5) :
    Location.Located (R (p.fit T)) ∧ MainAndOuter (R (p.fit T)) T ∧
    ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧
      Location.Located (R (p.fit U)) ∧ MainAndOuter (R (p.fit U)) U := by
  obtain ⟨hc,U,hu,he,hc'⟩ :=
    Geo.regular_by_integer ht hk hp E5.integer_checks (Geo.tables_checked hp)
  exact ⟨(E5.located ht hk hp).1,hc,U,hu,he,(E5.located hu hk hp).1,hc'⟩

theorem branches_both (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5) :
    Geo.Count (R (p.fit T)) ∧ Geo.Side (R (p.fit T)) T ∧
    ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧
      Geo.Side (fun x => R (p.fit T) (-x)) U :=
  Geo.branches_by_integer ht hk hp E5.integer_checks (Geo.tables_checked hp)

theorem canonical_main :
    ∀ T ∈ classical.canonical, MainAndOuter (R (classical.fit T)) T :=
  fun _ ht => (canonical_both ht (by norm_num [classical]) (by norm_num [classical])).2.1


end Wits.Gaussian.V14.Staircase.Central77
