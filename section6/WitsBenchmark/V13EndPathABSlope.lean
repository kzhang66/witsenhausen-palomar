/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABResiduals

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {r x a b e : ℝ} {F : ℂ → ℂ} {f : ℝ → ℝ}
variable {p q y : Fin 7 → ℝ}

def higher7 (p : Fin 7 → ℝ) := ∑ j : Fin 5, ((j.succ.succ.val:ℝ)*|p j.succ.succ|)
def testedRate := (force7 1-higher7 force7-1/10^16)/0.000000035

theorem first7 (p : Fin 7 → ℝ) : poly7 p 0 = p 0 := by
  rw [poly7,Fin.sum_univ_succ]
  simp

theorem second7 (p : Fin 7 → ℝ) (r : ℝ) :
    dpoly7 p r = p 1 + ∑ j : Fin 5, p j.succ.succ*((j.succ.succ.val:ℝ)*r^(j.succ.succ.val-1)) := by
  rw [dpoly7,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp

theorem slope7_bound (p : Fin 7 → ℝ) (hr : |r| ≤ 1) :
    p 1-higher7 p ≤ dpoly7 p r := by
  rw [second7]
  have hh : |∑ j : Fin 5, p j.succ.succ*((j.succ.succ.val:ℝ)*r^(j.succ.succ.val-1))| ≤ higher7 p := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j.succ.succ.val),
      mul_comm _ |p j.succ.succ|]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (abs_nonneg _) hr)) (abs_nonneg _)
  linarith only [(abs_le.mp hh).1]

theorem center_value (ha : |force7 0| < 1/10^22) : |force0 pinned| ≤ 2/10^21 := by
  have hh := exact_interpolation (phaseSamples force430) 3
  rw [show sample7 3 = 0 by norm_num [sample7,show (3:Fin 7).val=3 by rfl],first7] at hh
  change force7 0 = val430 (force430 (sweep (sample7 3))) at hh
  rw [show sweep (sample7 3) = pinned by norm_num [sweep,sample7,show (3:Fin 7).val=3 by rfl]] at hh
  rw [hh] at ha
  have hb := (phase_samples_verified (θ:=pinned) (by norm_num)).2.2
  rw [abs_sub_comm] at hb
  linarith only [ha,hb,abs_sub_abs_le_abs_sub (force0 pinned) (val430 (force430 pinned))]

theorem force_slope (hd : PhaseDisk f)
    (he : ∀ θ, |θ-pinned| ≤ 0.000000035 → |force0 θ-f θ| ≤ 1/10^30)
    (hr : |r| ≤ 1) :
    |deriv (fun x => f (sweep x)) r-dpoly7 force7 r| ≤ 2/10^17 := by
  obtain ⟨F,hh⟩ := hd
  have hy : sampleError7 (centerRow f) (phaseSamples force430) (2/10^21) := by
    intro j
    simp only [phaseSamples,sweep_center]
    have ht := sweep_range (sample_radius j)
    exact (abs_sub_le _ (force0 (sweep (sample7 j))) _).trans
      ((add_le_add (phase_samples_verified ht).2.2.le (he _ ht)).trans (by norm_num))
  have hs := derivative_control (solved_coeff hh hy) hr
  rw [abs_sub_comm] at hs
  have ht := fine_deriv_tail hh hr
  rw [sweep_center] at ht
  exact (abs_sub_le _ (dpoly7 (coef7 F) r) _).trans ((add_le_add ht.le hs).trans (by norm_num))

end Wits.Gaussian.V13.FixedPath
