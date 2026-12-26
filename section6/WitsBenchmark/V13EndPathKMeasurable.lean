/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKMeasure_M
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

def permitted (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) (L : Fin 13 → ℝ) : Prop :=
  ∀ i, ∀ᵐ x ∂volume.restrict (switchSet θ v i),
    |T x-L i| ≤ 0.33 ∧ allowed (phaseCenter θ) i (T x)

theorem real_continuous (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) :
    Continuous (raised θ v i) := by
  have hz : Continuous (localZ θ i) := by unfold localZ;fun_prop
  unfold raised realSignal cellSeries
  apply Continuous.add _ continuous_const
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.mul ((cheb_cont k.val).comp hz)

theorem start_continuous (θ : ℝ) (v : Fin 14 → ℝ) : Continuous (realStart θ v) :=
  continuous_prod_of_discrete_left.mpr (real_continuous θ v)

theorem direction_measurable (θ : ℝ) (v : Fin 14 → ℝ) (hm : Measurable T) :
    Measurable (direction θ v T) :=
  (hm.comp measurable_snd).sub (start_continuous θ v).measurable

theorem label_values (hm : Measurable T) (ha : permitted θ v T L) (i : Fin 13) :
    ∀ᵐ p ∂indexed θ v i, p.1 = i ∧ p.2 ∈ switchSet θ v i ∧
      |T p.2-L i| ≤ 0.33 ∧ allowed (phaseCenter θ) i (T p.2) := by
  unfold indexed
  refine (ae_map_iff (show Measurable (fun x : ℝ => (i,x)) by fun_prop).aemeasurable ?_).mpr ?_
  · change MeasurableSet {p : Label | p.1 = i ∧ p.2 ∈ switchSet θ v i ∧
      |T p.2-L i| ≤ 0.33 ∧ allowed (phaseCenter θ) i (T p.2)}
    unfold allowed switchSet
    simp only [imp_iff_not_or,mem_Ioc,setOf_and,setOf_or]
    refine MeasurableSet.inter (measurable_fst (measurableSet_singleton i)) ?_
    refine MeasurableSet.inter (.inter (measurableSet_lt measurable_const measurable_snd)
      (measurableSet_le measurable_snd measurable_const)) ?_
    exact MeasurableSet.inter (measurableSet_le ((hm.comp measurable_snd).sub measurable_const).abs
      measurable_const) (.inter (.union (.const _) (measurableSet_le measurable_const
      (hm.comp measurable_snd))) (.union (.const _) (measurableSet_le (hm.comp measurable_snd)
        measurable_const)))
  · apply (withDensity_absolutelyContinuous (volume.restrict (switchSet θ v i))
      (fun x => ENNReal.ofReal (sourcePdf x))).ae_le
    filter_upwards [ae_restrict_mem (μ:=volume)
      (show MeasurableSet (switchSet θ v i) from measurableSet_Ioc),ha i] with x hx ht
    exact ⟨rfl,hx,ht⟩

theorem indexed_pos (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) : indexed θ v i ≠ 0 := by
  have he := true_bounds (t:=displaced θ v)
    (fun j => (cut_displacement ht hv j).trans (by norm_num)) i
  rw [←mass_from_labels ht hv] at he
  have hp := (mul_pos massUnit_pos (loN_pos i)).trans_le he.1
  intro h
  simp [weights,h] at hp

theorem combined_pos (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002) :
    combined θ v ≠ 0 := by
  intro h
  rw [combined,←Measure.sum_fintype,Measure.sum_eq_zero] at h
  exact indexed_pos ht hv 0 (h 0)

end Wits.Gaussian.V13.FixedPath
