/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKTest1400_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


theorem columns_for_intervals {m : Fin 13 → ℝ} (hm : boxedMass m) (i : Fin 13) :
    SixBounds m (separation centerRef) i := by
  have h1400 := column_sound hm column_1400 i
  have h1600 := column_sound hm column_1600 i
  have h1800 := column_sound hm column_1800 i
  have h1950 := column_sound hm column_1950 i
  have h2050 := column_sound hm column_2050 i
  have h2150 := column_sound hm column_2150 i
  norm_num [abscissa] at h1400 h1600 h1800 h1950 h2050 h2150
  unfold SixBounds
  norm_num
  exact ⟨h1400,h1600,h1800,h1950,h2050,h2150⟩

theorem mass_table {t : Fin 14 → ℝ} (ht : nearCuts t) (i : Fin 13) :
    SixBounds (cellMass t) (separation centerRef) i :=
  columns_for_intervals (true_bounds ht) i

theorem arbitrary_switches (t : Fin 14 → ℝ)
    (ht : ∀ i, |t i-cutRef i| ≤ 0.00200011) (i : Fin 13) :
    tableRow (cellMass t) (separation centerRef) 1.4 i ≤ 0.044 ∧
    tableRow (cellMass t) (separation centerRef) 1.6 i ≤ 0.183 ∧
    tableRow (cellMass t) (separation centerRef) 1.8 i ≤ 0.976 ∧
    tableRow (cellMass t) (separation centerRef) 1.95 i ≤ 3.416 ∧
    tableRow (cellMass t) (separation centerRef) 2.05 i ≤ 7.808 ∧
    tableRow (cellMass t) (separation centerRef) 2.15 i ≤ 17.812 :=
  mass_table (t:=t) (fun j => (ht j).trans (by norm_num)) i

theorem reference_table (i : Fin 13) :
    SixBounds (cellMass cutRef) (separation centerRef) i :=
  mass_table (t:=cutRef) (fun _ => by norm_num) i

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}

theorem with_real_masses {ν : Fin 13 → Measure Ω} [∀ i, IsFiniteMeasure (ν i)]
    {A L : Fin 13 → ℝ} {X : Ω → ℝ} {N W : ℝ} (hμ : Data μ U V M)
    (h' : Data μ (fun x => U x-X x) V N) (hw : W^2 = ∫ x, V x^2 ∂μ)
    (h : Trial μ ν U V M A centerRef L) {t : Fin 14 → ℝ} (ht : nearCuts t)
    (hm : weights ν = cellMass t) :
    ∀ a ∈ Icc (0:ℝ) 1, 0.08*W^2 ≤ deriv (deriv (paymentCost μ X U V 0.04)) a := by
  apply segment_lower hμ h' hw h
  rw [hm];exact mass_table ht

end Wits.Gaussian.V13.FixedPath
