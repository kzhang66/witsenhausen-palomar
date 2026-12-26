/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZAnchors_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


theorem physical_coordinate (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (x : ℝ) :
    x = (phaseCut θ i.succ+phaseCut θ i.castSucc)/2 + phaseLength θ i/2*localZ θ i x := by
  have hp : 0 < phaseLength θ i := (by norm_num : (0:ℝ)<6.58).trans (lengths ht i).1
  rw [localZ]
  field_simp
  unfold phaseLength
  ring

theorem shift_drift (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    |shift0 θ i-shift0 pinned i| ≤ 0.00000022 ∧
    |shift1 θ i-shift1 pinned i| ≤ 0.00000022 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (cut_drift ht i.succ)
  obtain ⟨hl',hu'⟩ := abs_le.mp (cut_drift ht i.castSucc)
  obtain ⟨ha,hb⟩ := abs_le.mp (center_drift ht i)
  obtain ⟨hc,hd⟩ := abs_le.mp (coeff1_close ht i)
  have hh : coeff1 pinned i = (linearZ i:ℝ)/arcScale := by
    rw [coeff1,phaseVar,sub_self,zero_div,series_zero];rfl
  unfold shift0 shift1 phaseLength
  rw [abs_le,abs_le,hh,center_zero,switch_zero,switch_zero]
  constructor <;> constructor <;> linarith

theorem shift_estimate (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    |shift0 θ i| + |shift1 θ i| ≤ 4.541 := by
  obtain ⟨ha,hb⟩ := shift_drift ht i
  linarith [departure_center i,(abs_sub_abs_le_abs_sub (shift0 θ i) (shift0 pinned i)).trans ha,
    (abs_sub_abs_le_abs_sub (shift1 θ i) (shift1 pinned i)).trans hb]

theorem displacement (ht : |θ-pinned| ≤ 0.000000035)
    (hx : x ∈ Icc (phaseCut θ i.castSucc) (phaseCut θ i.succ)) :
    |realSignal θ i x-x| < 4.55 := by
  have hz := on_original ht hx
  have he : realSignal θ i x-x =
      (cellSeries θ i (localZ θ i x)-phaseCenter θ i-coeff1 θ i*localZ θ i x)+
      (shift0 θ i+shift1 θ i*localZ θ i x) := by
    unfold realSignal shift0 shift1
    linear_combination -(physical_coordinate ht i x)
  rw [he]
  refine (abs_add_le _ _).trans_lt ((add_le_add (residual_estimate ht hz i)
    (abs_add_le _ _)).trans_lt ?_)
  rw [abs_mul]
  linarith [shift_estimate ht i,mul_le_of_le_one_right (abs_nonneg (shift1 θ i)) hz]

end Wits.Gaussian.V13.FixedPath
