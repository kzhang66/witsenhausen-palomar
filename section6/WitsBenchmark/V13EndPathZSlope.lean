/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZDerivative

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


def slopeZ (θ : ℝ) (i : Fin 13) (z : ℝ) :=
  ∑ k : Fin 11, arcSeries (coeffRow i k) (phaseVar θ)*((k.val:ℝ)*auxT k.val z)

theorem slope_derivative (θ : ℝ) (i : Fin 13) (z : ℝ) :
    HasDerivAt (cellSeries θ i) (slopeZ θ i z) z :=
  HasDerivAt.sum (u:=Finset.univ)
    (A:=fun k : Fin 11 => fun t => arcSeries (coeffRow i k) (phaseVar θ)*cheb k.val t)
    (fun k _ => (derivative_cheb k.val z).const_mul _)

theorem physical_slope (θ : ℝ) (i : Fin 13) (x : ℝ) :
    HasDerivAt (realSignal θ i) (slopeZ θ i (localZ θ i x)*(2/phaseLength θ i)) x := by
  have hd : HasDerivAt (localZ θ i) (2/phaseLength θ i) x := by
    simpa only [mul_one] using! (((((hasDerivAt_id' x).sub_const (phaseCut θ i.castSucc)).const_mul 2).div_const (phaseLength θ i)).sub_const 1)
  exact (slope_derivative θ i (localZ θ i x)).comp x hd

theorem estimate_mode (i : Fin 13) (k : Fin 11) {R z : ℝ} (hr : 1 ≤ R)
    (hb : ∀ j, j ≤ k.val → |cheb j z| ≤ R) (hs : |phaseVar θ| ≤ 1) :
    |arcSeries (coeffRow i k) (phaseVar θ)*((k.val:ℝ)*auxT k.val z)| ≤
      ((absRow (coeffRow i k):ℝ)*k.val^2)/arcScale*R := by
  rw [abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ k.val from Nat.cast_nonneg _)]
  refine (mul_le_mul (real_coeff _ hs)
    (mul_le_mul_of_nonneg_left (aux_bound k.val hr hb) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (div_nonneg (Nat.cast_nonneg _) arith_scale.le)).trans_eq ?_
  ring

theorem extension_slope (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hx : x ∈ Icc (displaced θ v i.castSucc) (displaced θ v i.succ)) :
    |deriv (realSignal θ i) x| < 0.065 := by
  let z := localZ θ i x
  have hh : |z| ≤ 1.001 := (extension_size ht hv hx).trans (by norm_num)
  have hl := (lengths ht i).1
  have hl' : 0 < phaseLength θ i := by linarith
  have ha : |slopeZ θ i z| ≤ (oscillation i:ℝ)/arcScale*1.2 := by
    rw [slopeZ,Fin.sum_univ_succ,oscillation,Nat.cast_sum,Finset.sum_div,Finset.sum_mul]
    simp only [Fin.val_zero,Nat.cast_zero,zero_mul,mul_zero,zero_add]
    refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun k : Fin 10 =>
      arcSeries (coeffRow i k.succ) (phaseVar θ)*((k.succ.val:ℝ)*auxT k.succ.val z))) ?_
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Nat.cast_mul,Nat.cast_pow]
    exact estimate_mode _ k.succ (by norm_num) (fun j hj => extended_range hh j (by omega))
      ((normalized_phase ht).trans (by norm_num))
  have he : (oscillation i:ℝ)*100 ≤ 15*arcScale := by exact_mod_cast (row_file i).2.1
  have hw : (oscillation i:ℝ)/arcScale ≤ 0.15 :=
    (div_le_iff₀ arith_scale).mpr (by linarith)
  rw [(physical_slope θ i x).deriv,abs_mul,abs_div,abs_of_pos hl',abs_of_pos (by norm_num : (0:ℝ)<2),
    ←mul_div_assoc,div_lt_iff₀ hl']
  unfold z at ha
  linarith

end Wits.Gaussian.V13.FixedPath
