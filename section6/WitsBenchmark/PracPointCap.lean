/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCountsFixed_T
public import WitsBenchmark.PracDProfile_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

theorem source_max :
    ((List.range 501).map massInt).all (fun n => decide (n ≤ 319152122)) = true := by
  rw [source_entries]
  decide +kernel

theorem point_max (i : ℤ) : pointMass i ≤ 319152122 := by
  rw [pointMass]
  split
  next hi =>
    have hi' := Finset.mem_Icc.mp hi
    apply of_decide_eq_true
    exact List.all_eq_true.mp source_max _ (List.mem_map.mpr
      ⟨i.natAbs,List.mem_range.mpr (by omega),rfl⟩)
  exact Nat.zero_le _

variable {L U : ℤ}

theorem interval_size (hl : L ≤ 88) (hu : U ≤ 88) :
    (Finset.Icc (-L) U).card ≤ 177 := by
  rw [Int.card_Icc];omega

theorem zMass_cap (hl : L ≤ 88) (hu : U ≤ 88) (k : ℤ) :
    zMass (Finset.Icc (-L) U) (origin pointMass k) ≤ 177*319152122 := by
  apply le_trans (Finset.sum_le_sum (fun i _ => point_max (k+i)))
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (interval_size hl hu)

theorem zSquare_cap (hl : L ≤ 88) (hu : U ≤ 88) (N : ℤ → ℕ) :
    zSquare (Finset.Icc (-L) U) N ≤ 88^2 * zMass (Finset.Icc (-L) U) N := by
  rw [zMass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hv := Finset.mem_Icc.mp hi
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

end Wits.Gaussian.Local.Table
