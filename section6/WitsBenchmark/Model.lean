module

public import WitsBenchmark.Definitions
public import Wits.I94
public import Wits.CanonicalPoints
public import Wits.GainGaps

@[expose] public section

/-! The model of `BenchmarkChallenge.lean` at `k = 1/5`, `σ = 5` is the model of the library, and `ι` is its
signal `I94`. -/

open MeasureTheory ProbabilityTheory Set Filter Topology

set_option autoImplicit false

noncomputable section

namespace Witsenhausen.Benchmark

open Wits.Gaussian Wits.Gaussian.Parameters Wits.Gaussian.Reference

/-! ### The model -/

theorem source_eq : source 5 = classical.source := rfl

theorem admissible_iff {s h : ℝ → ℝ} :
    Witsenhausen.Admissible 5 s h ↔ Wits.Gaussian.Admissible classical.source s h :=
  ⟨fun a => ⟨a.1, a.2, a.3, a.4⟩, fun a => ⟨a.1, a.2, a.3, a.4⟩⟩

theorem cost_eq (s h : ℝ → ℝ) : cost (1 / 5) 5 s h = classical.cost s h := rfl

theorem fit_eq (s : ℝ → ℝ) : fittedReceiver 5 s = classical.fit s := rfl

theorem optimal_eq : optimalCost (1 / 5) 5 = classical.optimum := by
  unfold optimalCost Parameters.optimum Jstar
  congr 1
  ext c
  simp only [admissible_iff]
  rfl

theorem signals_eq : optimalSignals (1 / 5) 5 = classical.canonical := by
  ext t
  change Witsenhausen.Admissible 5 t (classical.fit t) ∧
    classical.cost t (classical.fit t) = optimalCost (1 / 5) 5 ∧ _ ↔ _
  rw [admissible_iff, optimal_eq]
  rfl

theorem jump_pos {t : ℝ → ℝ} {x : ℝ} : 0 < jump t x ↔ x ∈ Gain.jumps t := sub_pos

/-! ### The reference signal -/

theorem chebyshev_eq (as : List ℝ) (n : ℕ) (z : ℝ) : chebyshevSum n as z = cheb n as z := by
  induction as generalizing n with
  | nil => rfl
  | cons a as ih => rw [chebyshevSum, cheb, ih]

theorem piece_eq (p : Reference.Piece) (x : ℝ) : pieceValue p x = branch p x := by
  rw [pieceValue, branch, chebyshev_eq]
  congr 2
  ring

theorem choose_eq (c : ℝ) (ps : List Reference.Piece) (x : ℝ) :
    piecewiseValue c ps x = choose c ps x := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [piecewiseValue, choose, ih, piece_eq]

theorem zero_literal : (0.000000000000000000000000000000000 : ℝ) = 0 := by norm_num
theorem last_literal : (70.50000000000000000000000000000000 : ℝ) = 70.5 := by norm_num

/-- The table of the Challenge is the table of the library, number by number. -/
theorem pieces_eq : referencePieces = pieces := by
  unfold referencePieces pieces pc0 pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8
  rw [zero_literal, last_literal]

theorem signal_eq : referenceSignal = I94 := by
  funext x
  unfold referenceSignal I94 odd
  rw [choose_eq, choose_eq, pieces_eq]
  rfl

theorem reference_cost :
    cost (1 / 5) 5 referenceSignal (fittedReceiver 5 referenceSignal) = benchmark := by
  rw [signal_eq]
  rfl

/-- Every optimal pair has a right-continuous version. -/
theorem version {s h : ℝ → ℝ} (hs : Wits.Gaussian.Admissible classical.source s h)
    (hp : classical.cost s h = classical.optimum) :
    ∃ t ∈ optimalSignals (1 / 5) 5, s =ᵐ[source 5] t := by
  obtain ⟨r, hr, he⟩ := classical.exact_optimal_rep hs hp
  rw [signals_eq]
  exact ⟨_, (classical.in_canonical hr).1, he.1⟩

end Witsenhausen.Benchmark

end
