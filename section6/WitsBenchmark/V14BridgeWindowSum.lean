/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeInward

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Parameters Reference Central
set_option maxHeartbeats 1200000
variable {T : ℝ → ℝ}

theorem spent_sum (ht : T ∈ classical.canonical) (c : Fin 12 → ℝ)
    (sep : ∀ i j x, x ∈ window (c i) → x ∈ window (c j) → i = j) :
    ∑ i, spent T (c i) ≤ classical.optimum := by
  classical
  obtain ⟨hi,hj⟩ := density_integral ht
  have hm (i : Fin 12) : MeasurableSet (window (c i)) := measurableSet_Icc
  have hf (i : Fin 12) (_ : i ∈ Finset.univ) :
      Integrable ((window (c i)).indicator (F T)) := hi.indicator (hm i)
  rw [← hj]
  have h : (∫ x, ∑ i, (window (c i)).indicator (F T) x) ≤ ∫ x, F T x := by
    apply integral_mono (integrable_finsetSum _ hf) hi
    intro x
    change (∑ i, (window (c i)).indicator (F T) x) ≤ F T x
    by_cases he : ∃ i, x ∈ window (c i)
    · obtain ⟨i,hi'⟩ := he
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),indicator_of_mem hi']
      exact fun j _ hn => indicator_of_notMem (fun hj' => hn (sep j i x hj' hi')) _
    rw [Finset.sum_eq_zero (fun i _ => indicator_of_notMem (fun hi' => he ⟨i,hi'⟩) _)]
    exact nn T x
  rw [integral_finsetSum _ hf] at h
  simp_rw [integral_indicator (hm _)] at h
  exact h

theorem mid_energy (ht : T ∈ classical.canonical) {x : ℝ} (hx : |x| ≤ 49.4) :
    val T x ≤ 105 := by
  have hh := classical.row_envelope ht.1 ht.2.1 (minimum ht x)
  have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at h
  change val T x ≤ (1/5:ℝ)^2*(x^2+(2*5)^2) at hh
  linarith only [hh,h]

end Wits.Gaussian.V14.Inward
