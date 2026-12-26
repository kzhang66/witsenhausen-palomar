/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP68LocalRows
public import WitsBenchmark.V14CP94Depot032
public import WitsBenchmark.V14CP94Depot047
public import WitsBenchmark.V14CP94Depot052
public import WitsBenchmark.V14CP93RowTwo

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Jumps
open Parameters Reference Geo.OuterTrial.FineGate.Force.Curved.Screen
set_option maxRecDepth 36000
set_option maxHeartbeats 11000000
set_option autoImplicit false
set_option Elab.async false
theorem local_numeric : LocalRows classical := by
  refine ⟨?_,?_,second_clear rfl⟩
  · intro s i j k m L β ξ c y v hrow hcell hn hk
    exact (first_risk_only rfl hrow hcell hn).mpr hk
  intro s i j k m L β ξ c y v hrow hs hn
  exact Below.risk75 rfl hrow hs hn

theorem start_numeric (hl : ∀ T ∈ classical.canonical, Wits.Gaussian.Local.Location.Located (R (classical.fit T))) :
    ∀ T ∈ classical.canonical, LocalStart T (R (classical.fit T)) := by
  intro T ht
  have hk : classical.k=0.2 := by norm_num [classical]
  refine start_of_local_rows ht rfl hk (hl T ht) local_numeric ?_
  intro r
  exact Wits.Gaussian.Local.Low.Incoming.continuation_row2 ht rfl (by rw [hk];norm_num)
end Wits.Gaussian.V14.Inward.Jumps
end
