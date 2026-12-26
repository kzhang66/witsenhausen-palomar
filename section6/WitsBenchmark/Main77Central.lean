/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main77Arcs_M
public import WitsBenchmark.V14CP98Proof014_T
public import WitsBenchmark.WarmReplayGeoTables

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S h : ℝ → ℝ}

theorem every_optimal_central (ha : Admissible p.source S h) (ho : p.cost S h = p.optimum)
    (hk : p.k=0.2) (hp : p.σ=5) : BothPackets p S h ∧ FourJumps p S := by
  have w := packets_of_checks ha ho hk hp E5.integer_checks (Geo.tables_checked hp)
  exact ⟨w,four_of_packets w⟩

theorem classical_four (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum) : FourJumps classical S :=
  (every_optimal_central ha ho (by norm_num [classical]) (by norm_num [classical])).2

end Wits.Gaussian.V14.Staircase.Central77
