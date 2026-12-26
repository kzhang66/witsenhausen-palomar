/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZNodeDisk

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {z τ : ℂ} {r : ℕ}

def widthRest (i : Fin 13) := ∑ k ∈ Finset.range 20, (intervalRow i (k+1)).natAbs

theorem interval_origin :
    ∀ i, 658*(arcScale:ℤ) < 100*(intervalRow i 0-widthRest i) ∧
      100*(intervalRow i 0+widthRest i) < 904*(arcScale:ℤ) := by decide +kernel

theorem interval_formula (θ : ℝ) (i : Fin 13) : phaseLength θ i =
    (∑ j ∈ Finset.range 21, (intervalRow i j:ℝ)*cheb j (phaseVar θ))/arcScale := by
  simp only [phaseLength,phaseCut,arcSeries,intervalRow,indexCut,Int.cast_sub,
    sub_mul,Finset.sum_sub_distrib,sub_div]

theorem length_full (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    6.58 < phaseLength θ i ∧ phaseLength θ i < 9.04 := by
  have hs : |phaseVar θ| ≤ 1 := by
    rw [phaseVar,abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.004)]
    exact (div_le_one (by norm_num : (0:ℝ)<0.004)).mpr ht
  have he : |∑ j ∈ Finset.range 20, (intervalRow i (j+1):ℝ)*cheb (j+1) (phaseVar θ)| ≤
      (widthRest i:ℝ) := by
    rw [widthRest,Nat.cast_sum]
    refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range 20) (fun k => (intervalRow i (k+1):ℝ)*cheb (k+1) (phaseVar θ))) ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul,Nat.cast_natAbs,Int.cast_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (cheb_bounded _ hs)
  have hh : 658*(arcScale:ℝ) < 100*((intervalRow i 0:ℝ)-widthRest i) ∧
      100*((intervalRow i 0:ℝ)+widthRest i) < 904*(arcScale:ℝ) := by
    exact_mod_cast interval_origin i
  rw [interval_formula,Finset.sum_range_succ',cheb,mul_one,lt_div_iff₀ arith_scale,
    div_lt_iff₀ arith_scale]
  constructor <;> linarith [abs_le.mp he]

theorem disk_real (ht : |θ-pinned| ≤ 0.004) : ‖(θ:ℂ)-(pinned:ℂ)‖ ≤ 0.004 := by
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs];exact ht

theorem physical_disk (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    DiskBound (sourceW (phaseCut θ) i) (complexSource (phaseCut θ) i) 60 :=
  source_disk ((by norm_num : (0:ℝ)<6.58).trans (length_full ht i).1) (length_full ht i).2

end Wits.Gaussian.V13.FixedPath
