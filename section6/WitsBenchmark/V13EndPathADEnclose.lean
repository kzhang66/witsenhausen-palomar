/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADActive_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def commonCap (y : ℝ) :=
  (Icc (-60:ℝ) 60).indicator (fun _ => (10:ℝ)^9) y+1/10^39*twoSided60 y

theorem commonCap_nn (y : ℝ) : 0 ≤ commonCap y :=
  add_nonneg (indicator_nonneg (fun _ _ => by positivity) _)
    (mul_nonneg (by norm_num) (decay_positive _))

theorem commonCap_int : Integrable commonCap := by
  have hi : IntegrableOn (fun _ : ℝ => (10:ℝ)^9) (Icc (-60:ℝ) 60) :=
    continuousOn_const.integrableOn_Icc
  exact (hi.integrable_indicator measurableSet_Icc).add (both_tails.1.const_mul _)

theorem broad_cap (hu : |u| ≤ 45) (y : ℝ) : broad y u ≤ commonCap y := by
  by_cases hy : |y| ≤ 60
  · rw [commonCap,indicator_of_mem (show y ∈ Icc (-60:ℝ) 60 from abs_le.mp hy)]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by norm_num) (decay_positive _)))
    have hg : gauss (y-u) ≤ 1 := by
      have hh := bell_mono (t:=y-u) (s:=0) (by simp)
      rw [show gauss 0 = unitFactor by simp [gauss]] at hh
      exact hh.trans (density_limit.trans (by norm_num))
    have hh := pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (61:ℝ)) hy) 2
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num))
      hg (bell_positive _).le (by norm_num)).trans (by norm_num)
  exact (broad_far (le_of_not_ge hy) hu).trans (le_add_of_nonneg_left
    (indicator_nonneg (fun _ _ => by positivity) _))

theorem active_common (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (q : Bool) (i : Fin 13) (y : ℝ) :
    |activeObs q θ i x y| ≤ commonCap y ∧ |activeDot q θ i x y| ≤ commonCap y := by
  have hh := broad_cap (phase_sizes ht hx i).2.2.2.1 y
  have hb := active_caps ht hx q i y
  exact ⟨hb.1.trans hh,hb.2.trans hh⟩

end Wits.Gaussian.V13.FixedPath
