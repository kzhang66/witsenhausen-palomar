/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKMeasurable

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

def allowance (θ : ℝ) (v : Fin 14 → ℝ) (L : Fin 13 → ℝ) (i : Fin 13) :=
  |phaseCenter θ i| + |L i| + |displaced θ v i.castSucc| + |displaced θ v i.succ|
def commonBound (θ : ℝ) (v : Fin 14 → ℝ) (L : Fin 13 → ℝ) :=
  1+∑ i, allowance θ v L i

theorem common_pos (θ : ℝ) (v : Fin 14 → ℝ) (L : Fin 13 → ℝ) :
    1 ≤ commonBound θ v L := le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => by unfold allowance;positivity)

theorem current_ranges (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hm : Measurable T) (ha : permitted θ v T L) (i : Fin 13) :
    ∀ᵐ p ∂indexed θ v i,
      |realStart θ v p| ≤ commonBound θ v L ∧
      |realStart θ v p - p.2| ≤ commonBound θ v L ∧
      |direction θ v T p| ≤ commonBound θ v L := by
  filter_upwards [label_values hm ha i] with p hp
  obtain ⟨hi,hx,hl,_⟩ := hp
  have hu : |realStart θ v p-phaseCenter θ i| < 0.20 := by
    rw [realStart,hi]
    exact (raised_band ht hv (Ioc_subset_Icc_self hx)).2
  have he : |realStart θ v p| ≤ 0.2+|phaseCenter θ i| := by
    linarith only [hu,abs_sub_abs_le_abs_sub (realStart θ v p) (phaseCenter θ i)]
  have hf : |T p.2| ≤ 0.33+|L i| := by
    linarith only [hl,abs_sub_abs_le_abs_sub (T p.2) (L i)]
  have hh : |p.2| ≤ |displaced θ v i.castSucc|+|displaced θ v i.succ| := by
    rw [abs_le]
    constructor
    · linarith [hx.1,neg_le_abs (displaced θ v i.castSucc),abs_nonneg (displaced θ v i.succ)]
    · linarith [hx.2,le_abs_self (displaced θ v i.succ),abs_nonneg (displaced θ v i.castSucc)]
  have hb : allowance θ v L i ≤ ∑ j, allowance θ v L j :=
    Finset.single_le_sum (f:=allowance θ v L) (fun _ _ => by unfold allowance;positivity)
      (Finset.mem_univ i)
  unfold commonBound
  unfold allowance at hb ⊢
  refine ⟨?_,(abs_sub _ _).trans ?_,(abs_sub _ _).trans ?_⟩ <;>
    linarith [abs_nonneg (L i),abs_nonneg (displaced θ v i.castSucc),
      abs_nonneg (displaced θ v i.succ)]

theorem path_data (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hm : Measurable T) (ha : permitted θ v T L) :
    Data (combined θ v) (realStart θ v) (direction θ v T) (commonBound θ v L) ∧
    Data (combined θ v) (fun p => realStart θ v p-p.2) (direction θ v T) (commonBound θ v L) := by
  have he := (start_continuous θ v).measurable
  have hd := direction_measurable θ v hm
  refine ⟨⟨combined_pos ht hv,common_pos _ _ _,he,hd,?_⟩,
    ⟨combined_pos ht hv,common_pos _ _ _,he.sub measurable_snd,hd,?_⟩⟩
  · rw [combined,←Measure.sum_fintype,Measure.ae_sum_iff]
    exact fun i => (current_ranges ht hv hm ha i).mono fun _ hx => ⟨hx.1,hx.2.2⟩
  · rw [combined,←Measure.sum_fintype,Measure.ae_sum_iff]
    exact fun i => (current_ranges ht hv hm ha i).mono fun _ hx => hx.2

end Wits.Gaussian.V13.FixedPath
