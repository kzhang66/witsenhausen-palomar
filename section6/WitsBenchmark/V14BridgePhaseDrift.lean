/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgePhaseData_M
public import WitsBenchmark.V14BridgeSixCutStrips

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
set_option maxRecDepth 24000
set_option maxHeartbeats 60000000
open ClassicalBounds ClassicalBounds.Strips Reference
variable {x : ℝ}
def moment2 (c : List ℤ) : ℕ := ∑ j ∈ Finset.range 21, (atIndex c j).natAbs * j^2
def speedCap : Fin 6 → ℕ := ![100001,102426,107237,114097,122511,132120]
def driftCap : Fin 6 → ℝ := ![1.0201e-9,1.045e-9,1.094e-9,1.164e-9,1.25e-9,3.89e-9]
def slot (k : Fin 12) : Fin 12 :=
  ⟨if side k then 6+(level k).val else 5-(level k).val,by have := (level k).isLt;split <;> omega⟩
def rank (k : Fin 12) : Fin 14 := (slot k).succ.castSucc

set_option maxHeartbeats 50000000
set_option maxRecDepth 24000
theorem speed_data : ∀ k : Fin 12, moment2 (arcColumns (initial (rank k))) * 250 * 100000 ≤
    speedCap (level k) * arcScale := by decide +kernel

theorem slope_estimate (c : List ℤ) (hx : |x| ≤ 1) :
    |arcSeries c x - arcSeries c 0| ≤ ((moment2 c:ℝ)*|x|)/arcScale := by
  rw [arcSeries,arcSeries,←sub_div,abs_div,abs_of_pos arith_scale]
  apply div_le_div_of_nonneg_right _ arith_scale.le
  rw [←Finset.sum_sub_distrib,moment2,Nat.cast_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h₁ := abs_le.mp hx
  have h₂ : (0:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  rw [←mul_sub,abs_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [basis h₁,basis h₂]
  simpa only [sub_zero] using cheb_basis j h₁ h₂

theorem speed_control {θ : ℝ} (ht : |θ-pinned| ≤ 1.02e-9) (k : Fin 12) :
    |phaseCut θ (rank k)-cutRef (rank k)| ≤
    (speedCap (level k):ℝ)/100000*1.02e-9 := by
  let c := arcColumns (initial (rank k))
  have hs : (moment2 c:ℝ)*250*100000 ≤ (speedCap (level k):ℝ)*arcScale := by
    exact_mod_cast speed_data k
  have hp : |phaseVar θ| ≤ 250*1.02e-9 := by
    rw [phaseVar,abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.004),div_le_iff₀ (by norm_num : (0:ℝ)<0.004)]
    linarith
  rw [←switch_zero,phaseCut,phaseCut,show phaseVar pinned = 0 by simp [phaseVar]]
  refine (slope_estimate c (hp.trans (by norm_num))).trans ?_
  rw [div_le_iff₀ arith_scale]
  linarith only [hs,mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ moment2 c by positivity)]


set_option maxHeartbeats 24000000
theorem center_data (k : Fin 12) :
    (speedCap (level k):ℝ)/100000*1.02e-9 + |cutRef (rank k)-center k| ≤ driftCap (level k) := by
  fin_cases k
  · change (speedCap ⟨0,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 7 - (pc1.1)| ≤ driftCap ⟨0,by decide⟩
    rw [cutRef,show cutZ 7 = 2635699698814625328000 by decide +kernel]
    norm_num [driftCap,speedCap,pc1,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨1,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 8 - (pc2.1)| ≤ driftCap ⟨1,by decide⟩
    rw [cutRef,show cutZ 8 = 7970888244359954555200 by decide +kernel]
    norm_num [driftCap,speedCap,pc2,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨2,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 9 - (pc3.1)| ≤ driftCap ⟨2,by decide⟩
    rw [cutRef,show cutZ 9 = 13497853696644348471200 by decide +kernel]
    norm_num [driftCap,speedCap,pc3,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨3,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 10 - (pc4.1)| ≤ driftCap ⟨3,by decide⟩
    rw [cutRef,show cutZ 10 = 19335072991225487465600 by decide +kernel]
    norm_num [driftCap,speedCap,pc4,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨4,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 11 - (pc5.1)| ≤ driftCap ⟨4,by decide⟩
    rw [cutRef,show cutZ 11 = 25577677512590866040800 by decide +kernel]
    norm_num [driftCap,speedCap,pc5,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨5,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 12 - (pc6.1)| ≤ driftCap ⟨5,by decide⟩
    rw [cutRef,show cutZ 12 = 32297330490771661380800 by decide +kernel]
    norm_num [driftCap,speedCap,pc6,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨0,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 6 - (-pc1.1)| ≤ driftCap ⟨0,by decide⟩
    rw [cutRef,show cutZ 6 = -2635699698814602672800 by decide +kernel]
    norm_num [driftCap,speedCap,pc1,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨1,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 5 - (-pc2.1)| ≤ driftCap ⟨1,by decide⟩
    rw [cutRef,show cutZ 5 = -7970888244359899940800 by decide +kernel]
    norm_num [driftCap,speedCap,pc2,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨2,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 4 - (-pc3.1)| ≤ driftCap ⟨2,by decide⟩
    rw [cutRef,show cutZ 4 = -13497853696644266336800 by decide +kernel]
    norm_num [driftCap,speedCap,pc3,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨3,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 3 - (-pc4.1)| ≤ driftCap ⟨3,by decide⟩
    rw [cutRef,show cutZ 3 = -19335072991225376508000 by decide +kernel]
    norm_num [driftCap,speedCap,pc4,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨4,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 2 - (-pc5.1)| ≤ driftCap ⟨4,by decide⟩
    rw [cutRef,show cutZ 2 = -25577677512590724224800 by decide +kernel]
    norm_num [driftCap,speedCap,pc5,arcScale,Matrix.cons_val,abs_div]
  · change (speedCap ⟨5,by decide⟩:ℝ)/100000*1.02e-9 + |cutRef 1 - (-pc6.1)| ≤ driftCap ⟨5,by decide⟩
    rw [cutRef,show cutZ 1 = -32297330490771480672000 by decide +kernel]
    norm_num [driftCap,speedCap,pc6,arcScale,Matrix.cons_val,abs_div]

theorem total_drift {θ : ℝ} (ht : |θ-pinned| ≤ 1.02e-9) (k : Fin 12) :
    |phaseCut θ (rank k)-center k| ≤ driftCap (level k) :=
  (abs_sub_le _ (cutRef (rank k)) _).trans
    ((add_le_add_left (speed_control ht k) _).trans (center_data k))


end Wits.Gaussian.V14.Inward.Arc
