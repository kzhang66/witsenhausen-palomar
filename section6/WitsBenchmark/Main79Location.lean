/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP98Proof014_T
public import WitsBenchmark.WarmReplayGeoTables

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option autoImplicit false
set_option Elab.async false

/-- The exact source-localization premise used by the geometric entry argument. -/
theorem canonical_location :
    ∀ T ∈ classical.canonical, Location.Located (R (classical.fit T)) := by
  intro T ht
  exact (E5.located ht (by norm_num [classical]) (by norm_num [classical])).1

/-- The fitted risk is intrinsic to the input law. Each orientation uses
its own canonical representative, without any symmetry assumption. -/
theorem every_optimal_location {p : Parameters} {S h : ℝ → ℝ}
    (ha : Admissible p.source S h) (ho : p.cost S h = p.optimum)
    (hk : p.k = 0.2) (hp : p.σ = 5) :
    Location.Located (R (p.fit S)) ∧ Geo.Count (R (p.fit S)) ∧
      Geo.Locations (R (p.fit S)) ∧
      ∃ T ∈ p.canonical, S =ᵐ[p.source] T ∧ MainAndOuter (R (p.fit S)) T ∧
      ∃ U ∈ p.canonical, U =ᵐ[p.source] Remote.flipLaw T ∧
        Location.Located (R (p.fit U)) ∧ Geo.Count (R (p.fit U)) ∧
        Geo.Locations (R (p.fit U)) ∧ MainAndOuter (R (p.fit U)) U := by
  obtain ⟨t,ht,hst⟩ := p.exact_optimal_rep ha ho
  have hc := (p.in_canonical ht).1
  have hfit : p.fit S = p.fit (p.T t) := congrArg post (Measure.map_congr hst.1)
  rw [hfit]
  obtain ⟨hl,hn,hw⟩ := E5.located hc hk hp
  obtain ⟨hm,U,hu,he,hmu⟩ :=
    Geo.regular_by_integer hc hk hp E5.integer_checks (Geo.tables_checked hp)
  obtain ⟨hl',hn',hw'⟩ := E5.located hu hk hp
  exact ⟨hl,hn,hw,p.T t,hc,hst.1,hm,U,hu,he,hl',hn',hw',hmu⟩

end Wits.Gaussian.V14.Staircase.Central77
