module

public import WitsBenchmark.Statements
public import WitsBenchmark.Final

@[expose] public section

/-! The statements of `BenchmarkChallenge.lean`, each proved by the theorem of the same name in
`WitsBenchmark/Statements.lean`. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open Wits.Gaussian.V14

set_option autoImplicit false

noncomputable section

namespace Witsenhausen

/-! ## Theorem 6.1 -/

/-- **Equation (6.3).** The cost of `ι` with its fitted receiver. -/
theorem benchmark_reference :
    Admissible 5 referenceSignal (fittedReceiver 5 referenceSignal) ∧
    0.16692231009554064768261826809 <
      cost (1 / 5) 5 referenceSignal (fittedReceiver 5 referenceSignal) ∧
    cost (1 / 5) 5 referenceSignal (fittedReceiver 5 referenceSignal) <
      0.16692231009554064768261826810 :=
  Benchmark.benchmark_reference

/-- **Theorem 6.1, cost.** The cost of `ι` exceeds the optimal cost `J⋆` by a positive amount
below `9.82e-26`. The two bounds on `J⋆` agree to 24 decimal places, and `J⋆` rounds to
`0.166922310095540647682618`. -/
theorem benchmark_cost :
    0 < cost (1 / 5) 5 referenceSignal (fittedReceiver 5 referenceSignal) -
      optimalCost (1 / 5) 5 ∧
    cost (1 / 5) 5 referenceSignal (fittedReceiver 5 referenceSignal) -
      optimalCost (1 / 5) 5 < 9.82e-26 ∧
    0.166922310095540647682618169 < optimalCost (1 / 5) 5 ∧
    optimalCost (1 / 5) 5 < 0.166922310095540647682618269 ∧
    round (optimalCost (1 / 5) 5 * 10 ^ 24) = 166922310095540647682618 :=
  Benchmark.benchmark_cost Final.prior

/-- **Theorem 6.1, both actions.** Let `(s, h)` be any optimal pair, and run it and `ι` with
its fitted receiver on the same `X` and `Z`. The root mean square difference is less than
`1.3e-4` for the first actions and less than `1.7e-4` for the second actions, where each
receiver acts on its own observation. If both receivers act on the observation `ι(X) + Z`, it
is less than `1.34e-7`. For `h = h_s` these are the printed bounds. Both `(s, h)` and `(ι, h)`
are admissible, hence all three integrals are finite. Up to a null set, `s` is one of the
right-continuous optimal signals in `benchmark_jumps`. -/
theorem benchmark_pair (s h : ℝ → ℝ) (ha : Admissible 5 s h)
    (ho : cost (1 / 5) 5 s h = optimalCost (1 / 5) 5) :
    √(∫ x, (referenceSignal x - s x) ^ 2 ∂source 5) < 1.3e-4 ∧
    √(∫ w, (fittedReceiver 5 referenceSignal (referenceSignal w.1 + w.2) -
      h (s w.1 + w.2)) ^ 2 ∂(source 5).prod noise) < 1.7e-4 ∧
    √(∫ w, (fittedReceiver 5 referenceSignal (referenceSignal w.1 + w.2) -
      h (referenceSignal w.1 + w.2)) ^ 2 ∂(source 5).prod noise) < 1.34e-7 ∧
    Admissible 5 referenceSignal h ∧
    ∃ t ∈ optimalSignals (1 / 5) 5, s =ᵐ[source 5] t :=
  Benchmark.benchmark_pair Final.prior s h ha ho

/-- **Table of jumps in Section 6.3.** Every right-continuous optimal signal is strictly
increasing (see `branch_geometry` in the first entry) and has exactly twelve jumps on
`[-49.4, 49.4]`. There are six on the positive side (`e = 1`) and six on the negative side
(`e = -1`), at the tabulated distances from the origin and with the tabulated heights. On
each side the heights increase away from the origin. -/
theorem benchmark_jumps (t : ℝ → ℝ) (ht : t ∈ optimalSignals (1 / 5) 5) :
    StrictMono t ∧
    {x ∈ Icc (-49.4) 49.4 | 0 < jump t x}.ncard = 12 ∧
    ∀ e ∈ ({1, -1} : Set ℝ), ∃ r : Fin 6 → ℝ, StrictMono r ∧
      {x ∈ Ioc 0 49.4 | 0 < jump t (e * x)} = range r ∧
      (∀ i, |r i - (jumpDistance i).1| < (jumpDistance i).2 ∧
        |jump t (e * r i) - (jumpHeight i).1| < (jumpHeight i).2) ∧
      StrictMono fun i => jump t (e * r i) :=
  Benchmark.benchmark_jumps Final.prior t ht

end Witsenhausen

end
