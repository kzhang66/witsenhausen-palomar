/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKRange

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

def cellSeries (θ : ℝ) (i : Fin 13) (z : ℝ) :=
  ∑ k : Fin 11, arcSeries (coeffRow i k) (phaseVar θ)*cheb k.val z
def realSignal (θ : ℝ) (i : Fin 13) (x : ℝ) := cellSeries θ i (localZ θ i x)

def freeIndex (k : Fin 11) : Fin 14 :=
  if k.val < 6 then ⟨k.val+1, by omega⟩ else ⟨k.val+2, by omega⟩
def lifted (v : Fin 14 → ℝ) (i : Fin 13) :=
  ∑ k : Fin 11, ((atIndex (liftRows i) k.val:ℝ)/liftScale)*v (freeIndex k)
def raised (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (x : ℝ) :=
  realSignal θ i x + lifted v i

theorem lift_size (hv : ∀ j, |v j| ≤ 0.002) (i : Fin 13) : |lifted v i| ≤ 0.0022 := by
  have hl : (liftBound i:ℝ)*10 ≤ 11*liftScale := by exact_mod_cast (row_file i).2.2
  have hp : 0 < (liftScale:ℝ) := by norm_num [liftScale]
  have ht : (liftBound i:ℝ)/liftScale*0.002 ≤ 0.0022 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith
  refine le_trans ?_ ht
  rw [liftBound,Nat.cast_sum,Finset.sum_div,Finset.sum_mul]
  unfold lifted
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun k : Fin 11 => ((atIndex (liftRows i) k.val:ℝ)/liftScale)*v (freeIndex k))) ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul,abs_div,abs_of_pos hp,Nat.cast_natAbs,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (hv _) (div_nonneg (abs_nonneg _) hp.le)

theorem residual (θ : ℝ) (i : Fin 13) (z : ℝ) :
    cellSeries θ i z - phaseCenter θ i =
      ∑ k : Fin 10, arcSeries (coeffRow i k.succ) (phaseVar θ)*cheb k.succ.val z := by
  rw [cellSeries,Fin.sum_univ_succ]
  simp only [Fin.val_zero,cheb,mul_one,phaseCenter,add_sub_cancel_left]

theorem profile_deviation {z : ℝ} (ht : |θ-pinned| ≤ 0.000000035)
    (hz : |z| ≤ 1.001) (i : Fin 13) : |cellSeries θ i z-phaseCenter θ i| ≤ 0.168 := by
  have hs : |phaseVar θ| ≤ 1 := (normalized_phase ht).trans (by norm_num)
  have hp := arith_scale
  have hb : (others i:ℝ)*100 ≤ 14*arcScale := by exact_mod_cast (row_file i).1
  have hh : (others i:ℝ)/arcScale*1.2 ≤ 0.168 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith
  refine le_trans ?_ hh
  rw [residual,others,Nat.cast_sum,Finset.sum_div,Finset.sum_mul]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun k : Fin 10 => arcSeries (coeffRow i k.succ) (phaseVar θ)*cheb k.succ.val z)) ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul]
  exact mul_le_mul (real_coeff _ hs) (extended_range hz _ (by omega))
    (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) hp.le)

theorem raised_band (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hx : x ∈ Icc (displaced θ v i.castSucc) (displaced θ v i.succ)) :
    |realSignal θ i x-phaseCenter θ i| < 0.195 ∧
    |raised θ v i x-phaseCenter θ i| < 0.20 := by
  have hu : |realSignal θ i x-phaseCenter θ i| ≤ 0.168 :=
    profile_deviation ht ((extension_size ht hv hx).trans (by norm_num)) i
  unfold raised
  rw [add_sub_right_comm]
  exact ⟨hu.trans_lt (by norm_num),
    (abs_add_le _ _).trans_lt ((add_le_add hu (lift_size hv i)).trans_lt (by norm_num))⟩

end Wits.Gaussian.V13.FixedPath
