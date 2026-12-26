/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADConvert_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def postOffset (θ : ℝ) (i : Fin 13) (x y : ℝ) :=
  argW θ i x*(activeDot false θ i x y-2*argD θ i x*activeObs true θ i x y)

theorem offset_identity (θ : ℝ) (i : Fin 13) (x y : ℝ) :
    postOffset θ i x y = -2*fitPrime θ y*momentDiff θ y (fitted0 θ y) i x := by
  simp only [postOffset,activeDot,activeObs,obsVal,obsDot,partD,partF,if_true,Bool.false_eq_true,
    if_false,momentDiff,rowMass,argW]
  ring

theorem offset_bound (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) (y : ℝ) :
    |postOffset θ i x y| ≤ 2*commonCap y := by
  have hm := wide_mass ht i x
  have hp := commonCap_nn y
  rw [postOffset,abs_mul,abs_of_pos hm.1]
  refine (mul_le_mul hm.2 (abs_sub _ _) (abs_nonneg _) (by norm_num)).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (phase_sizes ht hx i).2.2.2.2.1
    (by norm_num : (0:ℝ) ≤ 2)) (active_common ht hx true i y).1 (abs_nonneg _) (by norm_num)
  linarith only [hp,h,(active_common ht hx false i y).2]

theorem offset_cont (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) :
    Continuous (Function.uncurry (postOffset θ i)) := by
  have ho := (phase_rows_cont ht true i).1
  have hd := (phase_rows_cont ht false i).2
  have hv := argD_cont (continuous_const (y:=θ)) (continuous_fst (Y:=ℝ)) i
  have hw := argW_cont (continuous_const (y:=θ)) (continuous_fst (Y:=ℝ)) i
  exact hw.mul (hd.sub ((continuous_const.mul hv).mul ho))

theorem summed_offset_zero (ht : |θ-pinned| ≤ 0.004) :
    (∑ i, referenceW (fun x => ∫ y, postOffset θ i x y)) = 0 := by
  rw [phase_exchange (offset_cont ht) (commonCap_int.const_mul 2) (fun i x hx => offset_bound ht hx i)]
  have he (y : ℝ) : (∑ i, referenceW (fun x => postOffset θ i x y)) = 0 := by
    simp only [offset_identity,referenceW,intervalIntegral.integral_const_mul,←Finset.mul_sum]
    rw [show (∑ i, ∫ x in (-1:ℝ)..1, momentDiff θ y (fitted0 θ y) i x) = 0 from wide_vanish ht y,
      mul_zero]
  simp only [he,integral_zero]

end Wits.Gaussian.V13.FixedPath
