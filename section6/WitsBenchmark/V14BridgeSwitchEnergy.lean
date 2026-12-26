/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeDistinctWindows
public import Wits.BoxConclusions

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800
variable {T : ℝ → ℝ} {x : ℝ} {d : Fin 12 → ℝ} {i : Fin 12}

theorem band_integral (ht : T ∈ classical.canonical) (hd : narrow d) (i : Fin 12) :
    (∫ x in band d i, F T x) ≤
      1.52/3*1.27e-9*spent T (center i) + fee (level i) := by
  let k := level i
  let m := chargeRate k * spent T (center i) + cap k * highD k
  have hs := spent_nn T (center i)
  have hf := (covers hd).finite (side i) (level i)
  have hl := (covers hd).lengths (side i) (level i)
  rw [patch,key_round] at hf hl
  have hmn : 0 ≤ m := by
    unfold m
    have ht₁ : 0 ≤ chargeRate k := by unfold chargeRate;split <;> norm_num
    have ht₂ : 0 ≤ cap k := by unfold cap;split <;> norm_num
    have ht₃ := (signs k).2.2
    positivity
  have hc : IntegrableOn (fun _ => m) (band d i) :=
    integrableOn_const (ne_of_lt ((lt_top_iff_ne_top.mpr hf)))
  apply (setIntegral_mono_on (density_integral ht).1.integrableOn hc
    (meas_band _ _) (fun _ hx => at_band ht hd hx)).trans
  rw [setIntegral_const,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hl hmn).trans
  have hr := mul_le_mul_of_nonneg_right (rate k) hs
  change width k*m ≤ _ + fee k
  unfold m fee
  linarith only [hr]

/-- Applies to *any* canonical optimizer and arbitrary offsets within the twelve
    indicated widths. No branch assignment or lower certificate is required. -/
theorem switch_energy (ht : T ∈ classical.canonical) (hd : narrow d) :
    (∫ x in moved (align d), val T x ∂classical.source) < 1.65e-10 := by
  let S := moved (align d)
  have hs : MeasurableSet S := (covers hd).moved_meas
  obtain ⟨hf,he⟩ := Gain.to_density ((finite ht).indicator hs)
  have hh : (fun x => dens classical x * S.indicator (val T) x) = S.indicator (F T) := by
    funext x;by_cases h : x ∈ S <;> simp [h,F]
  rw [hh] at hf he
  change (∫ x in S, val T x ∂classical.source) < _
  rw [← integral_indicator hs,← he]
  have hi (i : Fin 12) (_ : i ∈ Finset.univ) :
      Integrable ((band d i).indicator (F T)) := (density_integral ht).1.indicator (meas_band _ _)
  have h : (∫ x, S.indicator (F T) x) ≤ ∫ x, ∑ i, (band d i).indicator (F T) x := by
    apply integral_mono hf (integrable_finsetSum _ hi)
    intro x
    change S.indicator (F T) x ≤ ∑ i, (band d i).indicator (F T) x
    have hn (i : Fin 12) (_ : i ∈ Finset.univ) : 0 ≤ (band d i).indicator (F T) x :=
      indicator_nonneg (fun y _ => nn T y) x
    by_cases hx : x ∈ S
    · obtain ⟨i,hi'⟩ := in_band (show x ≠ align d x from hx)
      apply le_trans _ (Finset.single_le_sum hn (Finset.mem_univ i))
      rw [indicator_of_mem hx,indicator_of_mem hi']
    rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg hn
  rw [integral_finsetSum _ hi] at h
  apply lt_of_le_of_lt h
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => band_integral ht hd i)
  simp_rw [integral_indicator (meas_band d _)]
  apply lt_of_le_of_lt hl
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  have hu := TableBound.uniform_upper (p:=classical) (by norm_num [classical])
    (by norm_num [classical]) (by norm_num [classical])
  linarith only [spent_sum ht Strips.center distinct,hu,fees]

end Wits.Gaussian.V14.Inward
