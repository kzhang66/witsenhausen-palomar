/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GeoPressData

@[expose] public section

/-! ### V14GeoPressCheck -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
variable {p : Parameters} {i j k n X Y I : ℕ}

set_option maxHeartbeats 400000000
set_option Elab.async false

theorem press_lines : inspectAll (fun i => pressLine (40+i)) 74 = true := by decide +kernel

end Wits.Gaussian.V14.Geo
end

/-! ### V14GeoPressPacked -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
variable {p : Parameters} {i j k n X Y I : ℕ}

set_option maxHeartbeats 100000000
set_option Elab.async false

def pressMatch (n : ℕ) :=
  decide (pressPacked (40+n) = serial (pressTerm (40+n)) 25)

theorem press_bitmap : inspectAll pressMatch 74 = true := by decide +kernel

theorem press_match (hi : i ∈ Icc (40:ℕ) 113) :
    pressPacked i = ∑ n ∈ Finset.range 25, pressTerm i n := by
  obtain ⟨h₁,h₂⟩ := hi
  have h := inspect_spec _ press_bitmap (show i-40 < 74 by omega)
  unfold pressMatch at h
  rw [Nat.add_sub_of_le h₁,decide_eq_true_eq,serial_sum] at h
  exact h

end Wits.Gaussian.V14.Geo
end
