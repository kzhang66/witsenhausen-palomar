/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZPhysical

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


theorem amplitude_start (i : Fin 13) :
    |phaseCenter pinned i| ≤ 44.73 ∧ phaseCenter pinned 0 ≤ -44.72 ∧
    44.72 ≤ phaseCenter pinned 12 := by
  have h : |(central (coeffRow i 0):ℝ)| *100 ≤ 4473*(arcScale:ℝ) ∧
      4472*(arcScale:ℝ) ≤ -(central (coeffRow 0 0):ℝ)*100 ∧
      4472*(arcScale:ℝ) ≤ (central (coeffRow 12 0):ℝ)*100 := by
    exact_mod_cast And.intro (amplitude_check.1 i) amplitude_check.2
  unfold phaseCenter
  simp only [show phaseVar pinned = 0 by simp [phaseVar],series_zero,abs_div,
    abs_of_pos arith_scale,div_le_iff₀ arith_scale,le_div_iff₀ arith_scale]
  refine ⟨?_,?_,?_⟩ <;> linarith

def in_range (i : Fin 13) (u : ℝ) :=
  |u| < 44.99 ∧ (i = 0 → u < -44.01) ∧ (i = 12 → 44.01 < u)

theorem real_limits {u : ℝ} (ht : |θ-pinned| ≤ 0.000000035)
    (hu : |u-phaseCenter θ i| < 0.20) : in_range i u := by
  have hd := center_drift ht i
  rw [←center_zero] at hd
  have hd' := abs_le.mp hd
  have hu' := abs_lt.mp hu
  have hh := abs_le.mp (amplitude_start i).1
  refine ⟨abs_lt.mpr ⟨?_,?_⟩,?_,?_⟩
  · linarith
  · linarith
  · intro h;subst i;linarith [(amplitude_start 0).2.1]
  · intro h;subst i;linarith [(amplitude_start 12).2.2]

theorem original_geometry (ht : |θ-pinned| ≤ 0.000000035)
    (hx : x ∈ Icc (phaseCut θ i.castSucc) (phaseCut θ i.succ)) :
    (6.58 < phaseLength θ i ∧ phaseLength θ i < 9.04) ∧
    in_range i (realSignal θ i x) ∧ |realSignal θ i x-x| < 4.55 ∧
    |realSignal θ i x-phaseCenter θ i| < 0.195 ∧
    0.010 < deriv (realSignal θ i) x ∧ deriv (realSignal θ i) x < 0.060 := by
  have hh : |realSignal θ i x-phaseCenter θ i| ≤ 0.168 :=
    profile_deviation ht ((on_original ht hx).trans (by norm_num)) i
  exact ⟨lengths ht i,real_limits ht (hh.trans_lt (by norm_num)),displacement ht hx,
    hh.trans_lt (by norm_num),slope_band ht hx⟩

theorem displaced_geometry (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hx : x ∈ Icc (displaced θ v i.castSucc) (displaced θ v i.succ)) :
    in_range i (realSignal θ i x) ∧ in_range i (raised θ v i x) :=
  ⟨real_limits ht ((raised_band ht hv hx).1.trans (by norm_num)),
    real_limits ht (raised_band ht hv hx).2⟩

end Wits.Gaussian.V13.FixedPath
