/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKEnvelope

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

theorem actual_trial (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hm : Measurable T) (ha : permitted θ v T L) :
    Trial (combined θ v) (indexed θ v) (realStart θ v) (direction θ v T)
      (commonBound θ v L) (phaseCenter θ) centerRef L := by
  refine ⟨rfl,?_,fun j => (center_drift ht j).trans (by norm_num),center_sorted,
    fun j k h => (separated j k h).le,?_⟩
  · intro i
    exact ⟨indexed_pos ht hv i,common_pos _ _ _,(start_continuous θ v).measurable,
      direction_measurable θ v hm,
      (current_ranges ht hv hm ha i).mono fun _ hx => ⟨hx.1,hx.2.2⟩⟩
  intro i
  filter_upwards [label_values hm ha i] with p hp
  obtain ⟨hi,hx,hl,hr⟩ := hp
  rw [direction,add_sub_cancel,realStart,hi]
  exact ⟨(raised_band ht hv (Ioc_subset_Icc_self hx)).2.le,hl,hr⟩

def fixedF (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) :=
  paymentCost (combined θ v) Prod.snd (realStart θ v) (direction θ v T) 0.04

def travelSq (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) :=
  ∫ p, direction θ v T p^2 ∂combined θ v

theorem all_profile_curvature (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hm : Measurable T) (ha : permitted θ v T L) :
    ∀ a ∈ Icc (0:ℝ) 1, 0.08 * travelSq θ v T ≤ deriv (deriv (fixedF θ v T)) a := by
  obtain ⟨h,h'⟩ := path_data ht hv hm ha
  have hn : 0 ≤ travelSq θ v T := integral_nonneg fun x => sq_nonneg _
  have he := with_real_masses (X:=Prod.snd) (W:=Real.sqrt (travelSq θ v T))
    h h' (Real.sq_sqrt hn) (actual_trial ht hv hm ha)
    (t:=displaced θ v) (fun j => (cut_displacement ht hv j).trans (by norm_num))
    (mass_from_labels ht hv)
  rw [Real.sq_sqrt hn] at he
  exact he

theorem fixed_second_exists (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hm : Measurable T) (ha : permitted θ v T L) (a : ℝ) :
    DifferentiableAt ℝ (fixedF θ v T) a ∧ DifferentiableAt ℝ (deriv (fixedF θ v T)) a := by
  obtain ⟨h,h'⟩ := path_data ht hv hm ha
  have he := segment_cost (X:=Prod.snd) h h' 0.04 a
  exact ⟨he.1.differentiableAt,he.2.differentiableAt⟩

end Wits.Gaussian.V13.FixedPath
