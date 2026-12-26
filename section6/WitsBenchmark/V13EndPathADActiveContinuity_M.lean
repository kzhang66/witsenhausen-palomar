/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathADPoint

@[expose] public section

/-! ### V13EndPathADActiveContinuity -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem fitPrime_cont (ht : |θ-pinned| ≤ 0.004) : Continuous (fitPrime θ) := by
  have hd : Continuous (density0 θ) := by
    unfold density0 referenceW
    exact continuous_finsetSum _ fun i _ =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f:=fun y => rowMass θ y i) (argP_cont continuous_const continuous_fst continuous_snd i) _ _
  have hm : Continuous (momPrime θ) := by
    unfold momPrime referenceW
    exact continuous_finsetSum _ fun i _ =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f:=fun y => rateN θ y i) (rateN_cont continuous_const continuous_fst continuous_snd i) _ _
  have hp : Continuous (denPrime θ) := by
    unfold denPrime referenceW
    exact continuous_finsetSum _ fun i _ =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f:=fun y => rateP θ y i) (rateP_cont continuous_const continuous_fst continuous_snd i) _ _
  exact (hm.sub (hp.mul (phase_receiver_cont ht))).div hd fun y => (wide_den ht y).ne'

theorem phase_rows_cont (ht : |θ-pinned| ≤ 0.004) (q : Bool) (i : Fin 13) :
    Continuous (Function.uncurry (activeObs q θ i)) ∧
    Continuous (Function.uncurry (activeDot q θ i)) := by
  have hh := phase_receiver_cont ht
  have hb := fitPrime_cont ht
  have hu := series_cont θ i
  have hv : Continuous (argD θ i) := argD_cont continuous_const continuous_id i
  unfold Function.uncurry
  cases q <;> constructor <;> simp only [activeObs,activeDot,obsVal,obsDot,
    partF,partD,gauss,Bool.false_eq_true,if_false,if_true] <;> fun_prop

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathADFactor -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2450000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}
variable {c d e w B : ℝ}

theorem obs_factor_cap (q : Bool) (hB : 1 ≤ B) (he : |e| ≤ 90) (hz : |z| ≤ B) :
    |partF q e z| ≤ 8200*B := by
  cases q
  · rw [partF,if_neg (by decide),abs_pow]
    linarith only [pow_le_pow_left₀ (abs_nonneg _) he 2,hB]
  rw [partF,if_pos rfl,abs_mul]
  refine (mul_le_mul he (abs_add_le _ _) (abs_nonneg _) (by norm_num)).trans ?_
  rw [abs_one,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul he hz (abs_nonneg _) (by norm_num),hB]

theorem obs_factor_rate_cap (q : Bool) (hB : 1 ≤ B) (he : |e| ≤ 90) (hz : |z| ≤ B)
    (hc : |c| ≤ 136*B) (hd : |d| ≤ 2) : |partD q e z c d| ≤ 25000*B^2 := by
  have hp : 0 ≤ B := by linarith only [hB]
  have hh : 1 ≤ B^2 := one_le_pow₀ hB
  cases q
  · rw [partD,if_neg (by decide),abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := mul_le_mul he hc (abs_nonneg _) (by norm_num)
    nlinarith only [h,hB,hh,sq_nonneg (B-1)]
  rw [partD,if_pos rfl]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ := (abs_add_le (1:ℝ) (e*z))
  rw [abs_one,abs_mul] at h₁
  have h₂ : |1+e*z| ≤ 91*B := by
    linarith only [h₁,mul_le_mul he hz (abs_nonneg _) (by norm_num),hB]
  linarith only [mul_le_mul hc h₂ (abs_nonneg _) (by positivity),
    mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) he 2) hd (abs_nonneg _) (by norm_num),hh]

theorem obs_total_rate (q : Bool) (hB : 1 ≤ B) (he : |e| ≤ 90) (hz : |z| ≤ B)
    (hc : |c| ≤ 136*B) (hd : |d| ≤ 2) :
    |partD q e z c d+partF q e z*(z*d)| ≤ 45000*B^2 := by
  have hp : 0 ≤ B := by linarith only [hB]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [obs_factor_rate_cap q hB he hz hc hd,sq_nonneg B,
    mul_le_mul (obs_factor_cap q hB he hz) (mul_le_mul hz hd (abs_nonneg _) hp)
      (by positivity) (by positivity)]

end Wits.Gaussian.V13.FixedPath
end
end
