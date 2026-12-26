/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingFrontComparison
public import WitsBenchmark.V14SavingFullTrace
public import WitsBenchmark.V14SavingFunded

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

namespace Front
open Geo PacketEstimate
variable {q A F : ℝ}

open Hard.Price.Acc

theorem residual_test (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (he : Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hl : l ≤ a) :
    ∀ n < 11963, ¬Matches n a (r-a) (T r-r) (R (p.fit T) (T r)) :=
  fun n hn hm => reject hn ht hp hk he hr hl hm (all_trace n hn) (knot_proven hp n hn)

theorem initial_advance (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hj : Junction (R (p.fit T)) x a l)
    (he : Exterior (R (p.fit T)) T a b r)
    (hr : Regular (R (p.fit T)) a l r) (hs : PacketEstimate.Separated (R (p.fit T)) x a l)
    (hm : Locations (R (p.fit T))) (hn : Location.Located (R (p.fit T)))
    (hc : JoinOne T (R (p.fit T)) r) (h : Opening.Entire p) :
    Entered (R (p.fit T)) T a b r ∧ b < 19.70 :=
  screened ht hp (by rw [hk];norm_num) hj he hr hs hm hn hc
    (Opening.direct_test ht hp hk hj he hr hs h) all_trace (knot_proven hp)

end Front
end Wits.Gaussian.V14.Saving
