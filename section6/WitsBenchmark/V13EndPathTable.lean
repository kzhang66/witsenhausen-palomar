/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathCellMass

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ι → Measure Ω}
  [∀ i, IsFiniteMeasure (ν i)] {D₀ : ι → ι → ℝ} {J : ι → Set ℝ} {i : ι} {c z B : ℝ}

def tableEntry (m : ι → ℝ) (D₀ : ι → ι → ℝ) (z : ℝ) (i j : ι) :=
  (D₀ i j+0.66)*(m j/m i) * Real.exp (((z+0.66)^2-(D₀ i j-z)^2)/2)

def tableRow (m : ι → ℝ) (D₀ : ι → ι → ℝ) (z : ℝ) (i : ι) :=
  ∑ j ∈ Finset.univ.erase i, tableEntry m D₀ z i j

def weights (ν : ι → Measure Ω) (i : ι) := (ν i).real univ

def SixBounds (m : ι → ℝ) (D₀ : ι → ι → ℝ) (i : ι) : Prop :=
  tableRow m D₀ 1.4 i ≤ 0.044 ∧ tableRow m D₀ 1.6 i ≤ 0.183 ∧
  tableRow m D₀ 1.8 i ≤ 0.976 ∧ tableRow m D₀ 1.95 i ≤ 3.416 ∧
  tableRow m D₀ 2.05 i ≤ 7.808 ∧ tableRow m D₀ 2.15 i ≤ 17.812

omit [Fintype ι] [DecidableEq ι] in
theorem table_ratio (h : Data (ν i) U V M) (D₀ : ι → ι → ℝ) (z : ℝ) (j : ι) :
    remoteCap (ν j) z (D₀ i j) =
      tableEntry (weights ν) D₀ z i j * ((ν i).real univ*gauss (z+0.66)) := by
  have hp := positive_mass h
  have e1 : Real.exp (((z+0.66)^2-(D₀ i j-z)^2)/2)*Real.exp (-((z+0.66)^2/2)) =
      Real.exp (-((D₀ i j-z)^2/2)) := by
    rw [←Real.exp_add];congr 1;ring
  unfold remoteCap tableEntry weights gauss
  rw [←e1]
  field_simp

theorem weighted_remote (h : Data (ν i) U V M) (D₀ : ι → ι → ℝ)
    (ht : tableRow (weights ν) D₀ z i ≤ B) :
    ∑ j ∈ Finset.univ.erase i, remoteCap (ν j) z (D₀ i j) ≤
      B*((ν i).real univ*gauss (z+0.66)) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ht
    (mul_pos (positive_mass h) (bell_positive _)).le)
  unfold tableRow
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => table_ratio h D₀ z j)

end Wits.Gaussian.V13.FixedPath
