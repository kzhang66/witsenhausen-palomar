/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathADActiveContinuity_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def broad (y u : ℝ) := 45000*(61+|y|)^2*gauss (y-u)

theorem active_caps (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1)
    (q : Bool) (i : Fin 13) (y : ℝ) :
    |activeObs q θ i x y| ≤ broad y (cellSeries θ i x) ∧
    |activeDot q θ i x y| ≤ broad y (cellSeries θ i x) := by
  obtain ⟨_,_,_,hu,hd,_⟩ := phase_sizes ht hx i
  have he := (abs_sub _ _).trans ((add_le_add hu (wide_fit ht y)).trans (by norm_num : (45:ℝ)+45 ≤ 90))
  have hB : (1:ℝ) ≤ 61+|y| := by linarith only [abs_nonneg y]
  have hz : |y-cellSeries θ i x| ≤ 61+|y| := by linarith only [abs_sub y (cellSeries θ i x),hu]
  have hh := fitted_key_rate ht y
  unfold phaseFitCap phaseMult at hh
  have hc : |argD θ i x-fitPrime θ y| ≤ 136*(61+|y|) :=
    (abs_sub _ _).trans (by linarith only [hh,hd,abs_nonneg y])
  have hf := obs_factor_cap q hB he hz
  have hr := obs_total_rate q hB he hz hc (hd.trans (by norm_num))
  simp only [activeObs,activeDot,obsVal,obsDot,abs_mul,abs_of_pos (bell_positive _),broad]
  constructor
  · exact mul_le_mul_of_nonneg_right
      (by nlinarith only [hf,hB,sq_nonneg ((61+|y|)-1)]) (bell_positive _).le
  exact mul_le_mul_of_nonneg_right hr (bell_positive _).le

theorem broad_far (hy : 60 ≤ |y|) (hu : |u| ≤ 45) :
    broad y u ≤ 1/10^39*twoSided60 y := by
  have hh : 61+|y| ≤ 121*Real.exp (|y|-60) := by
    linarith only [Real.add_one_le_exp (|y|-60),hy]
  have ht := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,← Real.exp_nat_mul] at ht
  push_cast at ht
  have hp := (Real.exp_le_exp.mpr (by linarith only [hy] :
    2*(|y|-60) ≤ 3*(|y|-60)))
  have hl := mul_le_mul_of_nonneg_right (ht.trans
    (mul_le_mul_of_nonneg_left hp (by norm_num))) (bell_positive (y-u)).le
  unfold broad
  linarith only [hl,decay15 hy hu,decay_positive y]


end Wits.Gaussian.V13.FixedPath
