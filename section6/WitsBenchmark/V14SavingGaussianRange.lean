/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPureGauss7
public import WitsBenchmark.V14SavingTailsExact

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

theorem probed {i : ℕ} (hi : 160 ≤ i) (ht : i ≤ 615) : cdfOK i := by
  have hh : ∃ j < 8, 160+57*j ≤ i ∧ i < 160+57*j+57 :=
    ⟨(i-160)/57,by omega,by omega,by omega⟩
  obtain ⟨j,hj,hl,hu⟩ := hh
  have hs : inspectAll (fun t => decide (cdfOK (160+57*j+t))) 57 = true := by
    interval_cases j
    · exact gRange0
    · exact gRange1
    · exact gRange2
    · exact gRange3
    · exact gRange4
    · exact gRange5
    · exact gRange6
    · exact gRange7
  have hw := inspect_spec _ hs (show i-(160+57*j)<57 by omega)
  rw [Nat.add_sub_of_le hl] at hw
  exact of_decide_eq_true hw

open Central
theorem all_profiles (hp : p.σ=5) (i : ℕ) (hi : 160 ≤ i) (ht : i ≤ 615) :
    (readQ (fLow i) ≤ dens p (location i) ∧ dens p (location i) ≤ readQ (fHigh i)) ∧
    (readQ (qLow i) ≤ Geo.tail p (location i) ∧ Geo.tail p (location i) ≤ readQ (qHigh i)) :=
  ⟨pdf_true hp ht (probed hi ht),tail_true hp ht (probed hi ht)⟩

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
