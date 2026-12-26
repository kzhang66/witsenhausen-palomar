/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZSlope
public import WitsBenchmark.V13EndPathKMeasure_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


def coeff1 (θ : ℝ) (i : Fin 13) := arcSeries (coeffRow i 1) (phaseVar θ)

theorem coeff1_close (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    |coeff1 θ i - (linearZ i:ℝ)/arcScale| ≤ 0.00000011 := by
  have he := arc_drift _ (normalized_phase ht) (linear_check i).1
  rw [series_zero] at he
  exact he

theorem coeff1_bounds (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    0.115 ≤ coeff1 θ i ∧ coeff1 θ i ≤ 0.137 := by
  have he : 116*(arcScale:ℝ) ≤ (linearZ i:ℝ)*1000 ∧
      (linearZ i:ℝ)*1000 ≤ 136*arcScale := by
    exact_mod_cast And.intro (linear_check i).2.1 (linear_check i).2.2.1
  have hlu : 0.116 ≤ (linearZ i:ℝ)/arcScale ∧ (linearZ i:ℝ)/arcScale ≤ 0.136 := by
    rw [le_div_iff₀ arith_scale,div_le_iff₀ arith_scale]
    constructor <;> linarith
  obtain ⟨ha,hb⟩ := abs_le.mp (coeff1_close ht i)
  constructor <;> linarith

theorem slope_rest (θ : ℝ) (i : Fin 13) (z : ℝ) :
    slopeZ θ i z-coeff1 θ i =
      ∑ k : Fin 9, arcSeries (coeffRow i k.succ.succ) (phaseVar θ)*
        ((k.succ.succ.val:ℝ)*auxT k.succ.succ.val z) := by
  rw [slopeZ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,Nat.zero_add,Nat.cast_zero,Nat.cast_one,
    auxT,zero_mul,mul_zero,mul_one,zero_add]
  unfold coeff1
  rw [show (0:Fin 10).succ = 1 by rfl,add_sub_cancel_left]

theorem positive_slope (ht : |θ-pinned| ≤ 0.000000035) {z : ℝ} (hz : |z| ≤ 1) (i : Fin 13) :
    0.105 ≤ slopeZ θ i z ∧ slopeZ θ i z ≤ 0.147 := by
  have hp := arith_scale
  have hx : (quadratic i:ℝ)*100 ≤ arcScale := by exact_mod_cast (linear_check i).2.2.2.1
  have hh : (quadratic i:ℝ)/arcScale*1 ≤ 0.01 := by
    rw [mul_one,div_le_iff₀ hp];linarith
  have ha : |slopeZ θ i z-coeff1 θ i| ≤ (quadratic i:ℝ)/arcScale*1 := by
    rw [slope_rest,quadratic,Nat.cast_sum,Finset.sum_div,Finset.sum_mul]
    refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun k : Fin 9 =>
      arcSeries (coeffRow i k.succ.succ) (phaseVar θ)*((k.succ.succ.val:ℝ)*auxT k.succ.succ.val z))) ?_
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Nat.cast_mul,Nat.cast_pow]
    exact estimate_mode _ k.succ.succ le_rfl (fun j _ => cheb_bounded j hz)
      ((normalized_phase ht).trans (by norm_num))
  obtain ⟨hl,hu⟩ := abs_le.mp (ha.trans hh)
  constructor <;> linarith [coeff1_bounds ht i]

theorem on_original (ht : |θ-pinned| ≤ 0.000000035)
    (hx : x ∈ Icc (phaseCut θ i.castSucc) (phaseCut θ i.succ)) :
    |localZ θ i x| ≤ 1 := by
  have hp : 0 < phaseLength θ i := (by norm_num : (0:ℝ)<6.58).trans (lengths ht i).1
  rw [localZ,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
  unfold phaseLength
  constructor <;> linarith [hx.1,hx.2]

theorem slope_band (ht : |θ-pinned| ≤ 0.000000035)
    (hx : x ∈ Icc (phaseCut θ i.castSucc) (phaseCut θ i.succ)) :
    0.010 < deriv (realSignal θ i) x ∧ deriv (realSignal θ i) x < 0.060 := by
  have hh := positive_slope ht (on_original ht hx) i
  have hl := lengths ht i
  have hp : 0 < phaseLength θ i := by linarith
  rw [(physical_slope θ i x).deriv,←mul_div_assoc,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith

end Wits.Gaussian.V13.FixedPath
